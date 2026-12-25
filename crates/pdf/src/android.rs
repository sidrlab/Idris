// SPDX-License-Identifier: MPL-2.0
//! The pdf process on Android (ADR-0016): an isolated service, a new process
//! per request. The application binds it through a [`Launcher`] (the client
//! implements one over its Tauri plugin); this side makes the descriptors,
//! bounds the time and the reply, and checks the reply as on Linux.
//!
//! The service gets the PDF as a read-only descriptor and writes its reply
//! to a pipe whose read end only the core holds. Bytes in memory go through
//! a socket the core writes with `MSG_NOSIGNAL`: a service that stops
//! reading must not raise SIGPIPE in the core.

use std::io;
use std::os::fd::{AsFd, BorrowedFd, OwnedFd};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use rustix::event::{PollFd, PollFlags, Timespec, poll};
use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
use rustix::io::Errno;
use rustix::net::{AddressFamily, SendFlags, SocketFlags, SocketType, send, socketpair};
use rustix::pipe::{PipeFlags, pipe_with};

use crate::protocol::{self, Op, Reply, Request};
use crate::{Input, Limits, PdfError};

/// Binds the isolated pdf service of the application.
pub trait Launcher: Send + Sync {
    /// Binds a new isolated process and hands it `pdf` (read-only), `reply`
    /// (the write end of the reply pipe), the request `args` and the most
    /// bytes it may read from `pdf`. The descriptors are borrowed for the
    /// call only: the launcher duplicates what it keeps. Returns the id of
    /// the binding for [`Launcher::finish`].
    ///
    /// Must not be called on the thread the launcher itself needs (the
    /// Android main thread).
    fn start(
        &self,
        pdf: BorrowedFd<'_>,
        reply: BorrowedFd<'_>,
        args: Vec<String>,
        input_limit: u64,
    ) -> io::Result<u64>;

    /// Unbinds `id`; the system then ends the isolated process. Called once
    /// per started binding, whatever the outcome.
    fn finish(&self, id: u64);
}

/// The pdf service: one isolated process per request.
#[derive(Clone)]
pub struct PdfService {
    launcher: Arc<dyn Launcher>,
    pdfium: PathBuf,
    limits: Limits,
}

impl std::fmt::Debug for PdfService {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PdfService")
            .field("pdfium", &self.pdfium)
            .field("limits", &self.limits)
            .finish_non_exhaustive()
    }
}

/// Unbinds when the request ends, by any path.
struct Binding<'a> {
    launcher: &'a dyn Launcher,
    id: u64,
}

impl Drop for Binding<'_> {
    fn drop(&mut self) {
        self.launcher.finish(self.id);
    }
}

impl PdfService {
    /// `pdfium` — the absolute path of `libpdfium.so` in the application's
    /// native library directory.
    pub fn new(launcher: Arc<dyn Launcher>, pdfium: PathBuf, limits: Limits) -> Self {
        PdfService {
            launcher,
            pdfium,
            limits,
        }
    }

    crate::operations!();

    fn run(&self, pdf: Input, op: Op) -> Result<Reply, PdfError> {
        if crate::rejected(&self.limits, op) {
            return Err(PdfError::Rejected);
        }
        let request = Request {
            pdfium: self.pdfium.clone().into_os_string(),
            op,
            limits: self.limits.process,
        };
        let args = request
            .to_args()
            .into_iter()
            .map(|a| a.into_string().map_err(|_| PdfError::Rejected))
            .collect::<Result<Vec<_>, _>>()?;
        let (reply, reply_w) = pipe_with(PipeFlags::CLOEXEC).map_err(io_err(PdfError::Spawn))?;
        set_nonblocking(&reply).map_err(io_err(PdfError::Spawn))?;
        let (input, bytes): (OwnedFd, _) = match pdf {
            Input::File(f) => (f.into(), None),
            Input::Bytes(b) => {
                let (theirs, ours) = socketpair(
                    AddressFamily::UNIX,
                    SocketType::STREAM,
                    SocketFlags::CLOEXEC,
                    None,
                )
                .map_err(io_err(PdfError::Spawn))?;
                // Ours only: theirs is a different open file description.
                set_nonblocking(&ours).map_err(io_err(PdfError::Spawn))?;
                (theirs, Some((ours, b)))
            }
        };
        let deadline = Instant::now() + self.limits.timeout;
        let id = self
            .launcher
            .start(
                input.as_fd(),
                reply_w.as_fd(),
                args,
                self.limits.process.input,
            )
            .map_err(PdfError::Spawn)?;
        let _binding = Binding {
            launcher: &*self.launcher,
            id,
        };
        // The service holds its own copies; ours would keep the reply open.
        drop(reply_w);
        drop(input);
        let cap = protocol::max_reply_len(op, self.limits.max_text);
        let buf = exchange(&reply, bytes, cap, deadline)?;
        if protocol::is_cut_short(&buf) {
            return Err(PdfError::Ended);
        }
        crate::answer(op, &self.limits, &buf)
    }
}

fn io_err(f: fn(io::Error) -> PdfError) -> impl Fn(Errno) -> PdfError {
    move |e| f(e.into())
}

fn set_nonblocking(fd: &OwnedFd) -> Result<(), Errno> {
    let flags = fcntl_getfl(fd)?;
    fcntl_setfl(fd, flags | OFlags::NONBLOCK)
}

/// Writes `input` (if any) and reads the reply until it ends, at most
/// `cap + 1` bytes, until `deadline`. One thread: nothing is left blocked on
/// a descriptor when the request returns.
fn exchange(
    reply: &OwnedFd,
    mut input: Option<(OwnedFd, &[u8])>,
    cap: u64,
    deadline: Instant,
) -> Result<Vec<u8>, PdfError> {
    let mut buf = Vec::new();
    let mut chunk = vec![0u8; 64 << 10];
    loop {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(PdfError::Timeout);
        }
        let timeout = Timespec::try_from(left).unwrap_or(Timespec {
            tv_sec: i64::MAX,
            tv_nsec: 0,
        });
        let (readable, writable) = {
            let mut fds = vec![PollFd::new(reply, PollFlags::IN)];
            if let Some((socket, _)) = &input {
                fds.push(PollFd::new(socket, PollFlags::OUT));
            }
            match poll(&mut fds, Some(&timeout)) {
                Ok(_) | Err(Errno::INTR) => {}
                Err(e) => return Err(PdfError::Wait(e.into())),
            }
            (
                !fds[0].revents().is_empty(),
                fds.get(1).is_some_and(|f| !f.revents().is_empty()),
            )
        };
        if writable && let Some((socket, rest)) = &mut input {
            match send(socket.as_fd(), rest, SendFlags::NOSIGNAL) {
                Ok(n) => *rest = &rest[n..],
                Err(Errno::AGAIN | Errno::INTR) => {}
                // The service stopped reading: its error, not ours.
                Err(_) => *rest = &[],
            }
            if rest.is_empty() {
                // Closing our end is the end of input for the service.
                input = None;
            }
        }
        if readable {
            match rustix::io::read(reply, &mut chunk) {
                Ok(0) => return Ok(buf),
                Ok(n) => {
                    buf.extend_from_slice(&chunk[..n]);
                    if buf.len() as u64 > cap {
                        return Err(PdfError::TooLong);
                    }
                }
                Err(Errno::AGAIN | Errno::INTR) => {}
                Err(e) => return Err(PdfError::Wait(e.into())),
            }
        }
    }
}

/// The core's side against a fake launcher: a thread in place of the
/// isolated service, given the duplicated descriptors as the service would
/// be. What the real bridge and service do is the device check's
/// (`tools/android-pdf-check.sh`).
#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::fs::File;
    use std::io::{Read, Write};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::mpsc::{Receiver, Sender, channel};
    use std::sync::{LazyLock, Mutex};
    use std::thread::{self, JoinHandle};
    use std::time::Duration;

    use super::*;
    use crate::protocol::{PageSize, ProcessLimits};

    /// What the service gets: its copies of the descriptors and the request,
    /// and `unbound`, which ends once the core unbinds (as the system ends
    /// an isolated process without bindings).
    struct Service {
        pdf: File,
        reply: File,
        args: Vec<String>,
        unbound: Receiver<()>,
    }

    type Script = dyn Fn(Service) + Send + Sync;

    struct Fake {
        script: Box<Script>,
        refuse: bool,
        ids: AtomicU64,
        started: AtomicU64,
        finished: Mutex<Vec<u64>>,
        bindings: Mutex<HashMap<u64, Sender<()>>>,
        threads: Mutex<Vec<JoinHandle<()>>>,
    }

    impl Fake {
        fn new(script: impl Fn(Service) + Send + Sync + 'static) -> Arc<Fake> {
            Arc::new(Fake {
                script: Box::new(script),
                refuse: false,
                ids: AtomicU64::new(0),
                started: AtomicU64::new(0),
                finished: Mutex::new(Vec::new()),
                bindings: Mutex::new(HashMap::new()),
                threads: Mutex::new(Vec::new()),
            })
        }

        /// Waits for the service threads; a panic in one fails the test.
        fn join(&self) {
            for t in self.threads.lock().unwrap().drain(..) {
                t.join().expect("the fake service panicked");
            }
        }

        /// Every started binding was finished exactly once.
        fn assert_finished_once(&self) {
            let mut f = self.finished.lock().unwrap().clone();
            f.sort_unstable();
            let n = self.started.load(Ordering::SeqCst);
            assert_eq!(f, (1..=n).collect::<Vec<_>>(), "finish per started binding");
        }
    }

    impl Launcher for Arc<Fake> {
        fn start(
            &self,
            pdf: BorrowedFd<'_>,
            reply: BorrowedFd<'_>,
            args: Vec<String>,
            _input_limit: u64,
        ) -> io::Result<u64> {
            if self.refuse {
                return Err(io::Error::other("not bound"));
            }
            let (pdf, reply) = (pdf.try_clone_to_owned()?, reply.try_clone_to_owned()?);
            let id = self.ids.fetch_add(1, Ordering::SeqCst) + 1;
            let (tx, unbound) = channel();
            self.bindings.lock().unwrap().insert(id, tx);
            self.started.fetch_add(1, Ordering::SeqCst);
            let service = Service {
                pdf: File::from(pdf),
                reply: File::from(reply),
                args,
                unbound,
            };
            let me = Arc::clone(self);
            let t = thread::spawn(move || (me.script)(service));
            self.threads.lock().unwrap().push(t);
            Ok(id)
        }

        fn finish(&self, id: u64) {
            self.finished.lock().unwrap().push(id);
            self.bindings.lock().unwrap().remove(&id);
        }
    }

    /// The limit of the tests that expect a timeout.
    const TIMEOUT: Duration = Duration::from_millis(400);
    /// The limit of the others: far above what they take on a loaded
    /// machine, so they do not fail by timing.
    const PATIENT: Duration = Duration::from_secs(30);
    /// A fake service ends by itself after this, so a core that never times
    /// out fails the test instead of hanging it.
    const GIVE_UP: Duration = Duration::from_secs(5);

    fn limits(timeout: Duration) -> Limits {
        Limits {
            timeout,
            process: ProcessLimits {
                memory: 1 << 30,
                cpu_seconds: 5,
                input: 64 << 20,
            },
            ..Limits::default()
        }
    }

    fn pdf(fake: &Arc<Fake>) -> PdfService {
        pdf_with(fake, limits(PATIENT))
    }

    fn pdf_with(fake: &Arc<Fake>, limits: Limits) -> PdfService {
        PdfService::new(
            Arc::new(Arc::clone(fake)),
            "/lib/libpdfium.so".into(),
            limits,
        )
    }

    fn pages() -> Vec<PageSize> {
        vec![PageSize {
            width_pt: 595.0,
            height_pt: 842.0,
        }]
    }

    fn info_reply() -> Vec<u8> {
        protocol::encode_reply(&Reply::Info(pages()))
    }

    /// More than a socket buffer, so the core writes it over several polls.
    static BIG_INPUT: LazyLock<Vec<u8>> =
        LazyLock::new(|| (0..8u32 << 20).map(|i| (i % 251) as u8).collect());

    /// Reads the whole input and answers.
    fn answer_after_input(mut s: Service) {
        let mut got = Vec::new();
        s.pdf.read_to_end(&mut got).unwrap();
        assert!(got == *BIG_INPUT, "the input as the core sent it");
        s.reply.write_all(&info_reply()).unwrap();
    }

    #[test]
    fn a_reply_through_the_pipe_is_checked_and_returned() {
        let fake = Fake::new(answer_after_input);
        assert_eq!(pdf(&fake).info(Input::Bytes(&BIG_INPUT)).unwrap(), pages());
        fake.join();
        fake.assert_finished_once();
    }

    #[test]
    fn a_file_reaches_the_service_read_only() {
        let fake = Fake::new(|mut s: Service| {
            let mut got = Vec::new();
            s.pdf.read_to_end(&mut got).unwrap();
            assert_eq!(got, b"%PDF-file");
            assert!(
                s.pdf.write_all(b"x").is_err(),
                "the service's copy is read-only"
            );
            let req = Request::from_args(&s.args.iter().map(Into::into).collect::<Vec<_>>());
            assert_eq!(req.map(|r| r.op), Some(Op::Text { page: 2 }));
            s.reply
                .write_all(&protocol::encode_reply(&Reply::Text("t".into())))
                .unwrap();
        });
        let path = std::env::temp_dir().join(format!("idris-pdf-android-{}", std::process::id()));
        std::fs::write(&path, b"%PDF-file").unwrap();
        let file = File::open(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(pdf(&fake).text(Input::File(file), 2).unwrap(), "t");
        fake.join();
        fake.assert_finished_once();
    }

    #[test]
    fn a_silent_service_is_a_timeout_and_is_unbound() {
        let fake = Fake::new(|s: Service| {
            // Holds the reply open, reads nothing, until unbound.
            let _ = s.unbound.recv_timeout(GIVE_UP);
            drop(s.reply);
        });
        let t = Instant::now();
        let r = pdf_with(&fake, limits(TIMEOUT)).info(Input::Bytes(&BIG_INPUT));
        let took = t.elapsed();
        assert!(matches!(r, Err(PdfError::Timeout)), "{r:?}");
        // Well before GIVE_UP, when the fake would end by itself.
        assert!(
            took >= TIMEOUT && took < TIMEOUT + Duration::from_secs(2),
            "{took:?}"
        );
        fake.join();
        fake.assert_finished_once();
    }

    #[test]
    fn an_endless_reply_is_too_long() {
        let fake = Fake::new(|mut s: Service| {
            let chunk = vec![0u8; 1 << 16];
            // Until the core closes its read end (EPIPE: the test harness
            // ignores SIGPIPE, as Rust programs do).
            while s.reply.write_all(&chunk).is_ok() {}
        });
        let r = pdf(&fake).info(Input::Bytes(b"%PDF"));
        assert!(matches!(r, Err(PdfError::TooLong)), "{r:?}");
        fake.join();
        fake.assert_finished_once();
    }

    #[test]
    fn a_service_that_ends_without_reading_is_ended() {
        // Closes the input unread and the reply empty: the core's writes
        // fail and it stops writing; the reply ends.
        let fake = Fake::new(drop);
        let r = pdf(&fake).info(Input::Bytes(&BIG_INPUT));
        assert!(matches!(r, Err(PdfError::Ended)), "{r:?}");
        fake.join();
        fake.assert_finished_once();
    }

    #[test]
    fn a_reply_cut_short_is_ended_and_garbage_is_malformed() {
        for (bytes, ended) in [
            (info_reply()[..info_reply().len() - 1].to_vec(), true),
            (b"%PDF".to_vec(), true),
            (vec![0xAA; 64], false),
        ] {
            let fake = Fake::new(move |mut s: Service| s.reply.write_all(&bytes).unwrap());
            let r = pdf(&fake).info(Input::Bytes(b"%PDF"));
            if ended {
                assert!(matches!(r, Err(PdfError::Ended)), "{r:?}");
            } else {
                assert!(matches!(r, Err(PdfError::Malformed(_))), "{r:?}");
            }
            fake.join();
            fake.assert_finished_once();
        }
    }

    #[test]
    fn a_reply_of_exactly_the_most_bytes_is_read() {
        // The most a Text reply can have is HEADER + max_text bytes: that
        // passes, one byte more is TooLong.
        for (len, too_long) in [(16, false), (17, true)] {
            let fake = Fake::new(move |mut s: Service| {
                let mut reply = protocol::encode_reply(&Reply::Text("x".repeat(16)));
                if len == 17 {
                    reply.push(b'x');
                }
                let _ = s.reply.write_all(&reply);
            });
            let limits = Limits {
                max_text: 16,
                ..limits(PATIENT)
            };
            let r = pdf_with(&fake, limits).text(Input::Bytes(b"%PDF"), 1);
            if too_long {
                assert!(matches!(r, Err(PdfError::TooLong)), "{r:?}");
            } else {
                assert_eq!(r.unwrap(), "x".repeat(16));
            }
            fake.join();
            fake.assert_finished_once();
        }
    }

    #[test]
    fn a_reply_after_unbinding_is_not_read() {
        // The service answers only once unbound: too late, the core has
        // returned its timeout and closed the pipe.
        let fake = Fake::new(|mut s: Service| {
            let _ = s.unbound.recv_timeout(GIVE_UP);
            let _ = s.reply.write_all(&info_reply());
        });
        let r = pdf_with(&fake, limits(TIMEOUT)).info(Input::Bytes(b"%PDF"));
        assert!(matches!(r, Err(PdfError::Timeout)), "{r:?}");
        fake.join();
        fake.assert_finished_once();
    }

    #[test]
    fn concurrent_requests_get_their_own_replies() {
        let fake = Fake::new(|mut s: Service| {
            let page = match Request::from_args(&s.args.iter().map(Into::into).collect::<Vec<_>>())
                .map(|r| r.op)
            {
                Some(Op::Text { page }) => page,
                op => panic!("{op:?}"),
            };
            // Later requests answer first.
            thread::sleep(Duration::from_millis(u64::from(40 - page * 10)));
            s.reply
                .write_all(&protocol::encode_reply(&Reply::Text(format!(
                    "page {page}"
                ))))
                .unwrap();
        });
        let service = pdf(&fake);
        thread::scope(|sc| {
            let hs: Vec<_> = (1..=3)
                .map(|page| {
                    let service = &service;
                    sc.spawn(move || (page, service.text(Input::Bytes(b"%PDF"), page)))
                })
                .collect();
            for h in hs {
                let (page, r) = h.join().unwrap();
                assert_eq!(r.unwrap(), format!("page {page}"));
            }
        });
        fake.join();
        fake.assert_finished_once();
    }

    #[test]
    fn a_service_not_bound_is_spawn_and_not_finished() {
        let mut fake = Fake::new(drop);
        Arc::get_mut(&mut fake).unwrap().refuse = true;
        let r = pdf(&fake).info(Input::Bytes(b"%PDF"));
        assert!(matches!(r, Err(PdfError::Spawn(_))), "{r:?}");
        assert!(fake.finished.lock().unwrap().is_empty());
    }

    #[test]
    fn a_request_outside_the_limits_starts_nothing() {
        let fake = Fake::new(drop);
        let r = pdf(&fake).text(Input::Bytes(b"%PDF"), 0);
        assert!(matches!(r, Err(PdfError::Rejected)), "{r:?}");
        assert_eq!(fake.started.load(Ordering::SeqCst), 0);
    }
}

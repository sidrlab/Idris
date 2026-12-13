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
use std::os::fd::{AsFd, AsRawFd, OwnedFd, RawFd};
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
    /// bytes it may read from `pdf`. The descriptors are valid during the
    /// call only: the launcher duplicates what it keeps. Returns the id of
    /// the binding for [`Launcher::finish`].
    ///
    /// Must not be called on the thread the launcher itself needs (the
    /// Android main thread).
    fn start(
        &self,
        pdf: RawFd,
        reply: RawFd,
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
                input.as_raw_fd(),
                reply_w.as_raw_fd(),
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

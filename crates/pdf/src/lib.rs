// SPDX-License-Identifier: MPL-2.0
//! Idris pdf: the core's side of PDF parsing. PDFium runs only in a separate
//! process (DECISION §42, ADR-0016); this crate starts it, gives it the PDF,
//! bounds its time and the size of its answer, and checks the answer. It does
//! not link PDFium: the process is `idris-pdf-worker`.
//!
//! A crash, hang or garbage answer of the process is an [`PdfError`] for the
//! caller, never a failure of the core.

pub mod protocol;

use std::fs::File;
use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use protocol::{Malformed, Reply, Request};
pub use protocol::{Op, PageSize, PdfFailure, ProcessLimits, Raster, Unavailable};

/// Limits of one request.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// Wall-clock time from start to exit; then the process is killed.
    pub timeout: Duration,
    /// What the process sets on itself (ADR-0016).
    pub process: ProcessLimits,
    /// Largest raster side asked of the process, pixels.
    pub max_raster_side: u32,
    /// Largest text answer, bytes.
    pub max_text: u64,
}

impl Default for Limits {
    /// Conservative values for P1, not measured on large books (ADR-0016).
    fn default() -> Self {
        Limits {
            timeout: Duration::from_secs(20),
            process: ProcessLimits {
                memory: 2 << 30,
                cpu_seconds: 20,
                // A pipe is read into memory, which grows by doubling
                // within the 2 GiB of the process; files are not limited.
                input: 256 << 20,
            },
            max_raster_side: 8192,
            max_text: 16 << 20,
        }
    }
}

/// The PDF to parse.
pub enum Input<'a> {
    /// A file the core opened for reading; the process gets it as stdin.
    File(File),
    /// Bytes in memory; the process reads them from a pipe.
    Bytes(&'a [u8]),
}

/// Why a request gave no answer.
#[derive(Debug)]
pub enum PdfError {
    /// The process could not be started.
    Spawn(std::io::Error),
    /// The process did not finish within [`Limits::timeout`] and was killed.
    Timeout,
    /// The process ended without a complete answer or with a non-zero
    /// status: a crash, a signal, a limit.
    Crashed(ExitStatus),
    /// The answer was longer than any answer to the request can be.
    TooLong,
    /// The answer does not fit the request.
    Malformed(Malformed),
    /// PDFium could not do the operation.
    Pdf(PdfFailure),
    /// The process refused to start work.
    Unavailable(Unavailable),
    /// The request is outside [`Limits`]: page 0, a raster side of 0 or above
    /// the limit.
    Rejected,
    /// The process could not be waited for (its exit was not ours to see).
    Wait(std::io::Error),
}

/// Starts the pdf process for each request.
#[derive(Debug, Clone)]
pub struct PdfProcess {
    worker: PathBuf,
    pdfium: PathBuf,
    limits: Limits,
}

impl PdfProcess {
    /// `worker` — the `idris-pdf-worker` program; `pdfium` — the library it
    /// loads. Both are absolute paths inside the installed application.
    pub fn new(worker: PathBuf, pdfium: PathBuf, limits: Limits) -> Self {
        PdfProcess {
            worker,
            pdfium,
            limits,
        }
    }

    pub fn info(&self, pdf: Input) -> Result<Vec<PageSize>, PdfError> {
        match self.run(pdf, Op::Info)? {
            Reply::Info(pages) => Ok(pages),
            _ => Err(PdfError::Malformed(Malformed::Body)),
        }
    }

    /// Page `page` (from 1) no wider than `width` and no higher than
    /// `max_height` pixels.
    pub fn render(
        &self,
        pdf: Input,
        page: u32,
        width: u32,
        max_height: u32,
    ) -> Result<Raster, PdfError> {
        let side = 1..=self.limits.max_raster_side;
        if !side.contains(&width) || !side.contains(&max_height) {
            return Err(PdfError::Rejected);
        }
        let op = Op::Render {
            page,
            width,
            max_height,
        };
        match self.run(pdf, op)? {
            Reply::Render(r) => Ok(r),
            _ => Err(PdfError::Malformed(Malformed::Body)),
        }
    }

    /// The text layer of page `page` (from 1).
    pub fn text(&self, pdf: Input, page: u32) -> Result<String, PdfError> {
        match self.run(pdf, Op::Text { page })? {
            Reply::Text(t) => Ok(t),
            _ => Err(PdfError::Malformed(Malformed::Body)),
        }
    }

    fn run(&self, pdf: Input, op: Op) -> Result<Reply, PdfError> {
        if matches!(op, Op::Render { page: 0, .. } | Op::Text { page: 0 }) {
            return Err(PdfError::Rejected);
        }
        let request = Request {
            pdfium: self.pdfium.clone().into_os_string(),
            op,
            limits: self.limits.process,
        };
        let (stdin, bytes) = match pdf {
            Input::File(f) => (Stdio::from(f), None),
            Input::Bytes(b) => (Stdio::piped(), Some(b)),
        };
        let deadline = Instant::now() + self.limits.timeout;
        // No environment, no inherited directory: the process needs neither,
        // and the session bus address of the environment stays out of it.
        let mut command = Command::new(&self.worker);
        // Its own process group, so a timeout kills what it started too.
        #[cfg(unix)]
        std::os::unix::process::CommandExt::process_group(&mut command, 0);
        let mut child = command
            .args(request.to_args())
            .env_clear()
            .current_dir("/")
            .stdin(stdin)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(PdfError::Spawn)?;
        let cap = protocol::max_reply_len(op, self.limits.max_text);
        let outcome = thread::scope(|s| {
            if let (Some(bytes), Some(mut pipe)) = (bytes, child.stdin.take()) {
                // A process that stops reading gets EPIPE once it is killed;
                // the error is the process's, not ours. EPIPE, not SIGPIPE:
                // Rust programs ignore SIGPIPE, and the core is one.
                s.spawn(move || {
                    let _ = pipe.write_all(bytes);
                });
            }
            let mut stdout = child.stdout.take().expect("piped stdout");
            let (tx, rx) = mpsc::channel();
            s.spawn(move || {
                let mut buf = Vec::new();
                let r = (&mut stdout).take(cap + 1).read_to_end(&mut buf);
                let _ = tx.send(r.map(|_| buf));
            });
            // Invariant: the core does not ignore SIGCHLD, so an exited
            // process stays a zombie until it is reaped here. If the core
            // did, waiting fails (Wait::Lost) and the group is not killed
            // on that path; on a timeout the group would be killed after
            // the system had reaped the process (ADR-0016).
            let mut reaped = false;
            let outcome = match rx.recv_timeout(deadline.saturating_duration_since(Instant::now()))
            {
                Err(_) => Err(PdfError::Timeout),
                Ok(Ok(buf)) if buf.len() as u64 > cap => Err(PdfError::TooLong),
                Ok(read) => match wait_until(&mut child, deadline) {
                    Wait::Running => Err(PdfError::Timeout),
                    Wait::Lost(e) => {
                        // No group to kill: its ID may be someone else's.
                        reaped = true;
                        Err(PdfError::Wait(e))
                    }
                    Wait::Exited(status) => {
                        reaped = true;
                        if status.success() {
                            // Stdout failed but the process says it
                            // succeeded: an answer we did not get.
                            read.map_err(|_| PdfError::Crashed(status))
                        } else {
                            Err(PdfError::Crashed(status))
                        }
                    }
                },
            };
            if !reaped {
                // Not reaped yet, so its PID — the ID of its process group —
                // cannot belong to anyone else: kill the group, which takes
                // anything the process started and that holds its stdout.
                // Killing closes the pipes, so both threads end.
                kill_group(&child);
                let _ = child.kill();
                let _ = child.wait();
            }
            outcome
        });
        let buf = outcome?;
        match protocol::decode_reply(op, self.limits.max_text, &buf) {
            Ok(Reply::Failed(f)) => Err(PdfError::Pdf(f)),
            Ok(Reply::Unavailable(u)) => Err(PdfError::Unavailable(u)),
            Ok(reply) => Ok(reply),
            Err(m) => Err(PdfError::Malformed(m)),
        }
    }
}

#[cfg(unix)]
fn kill_group(child: &Child) {
    use rustix::process::{Pid, Signal, kill_process_group};
    if let Some(pid) = i32::try_from(child.id()).ok().and_then(Pid::from_raw) {
        let _ = kill_process_group(pid, Signal::KILL);
    }
}

#[cfg(not(unix))]
fn kill_group(_: &Child) {}

enum Wait {
    Exited(ExitStatus),
    Running,
    /// waitpid failed: the process is not ours to wait for any more (for
    /// example, SIGCHLD ignored in the core), so its PID may be reused.
    Lost(std::io::Error),
}

/// Waits for the process to exit until `deadline`.
fn wait_until(child: &mut Child, deadline: Instant) -> Wait {
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return Wait::Exited(status),
            Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(2)),
            Ok(None) => return Wait::Running,
            Err(e) => return Wait::Lost(e),
        }
    }
}

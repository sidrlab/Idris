// SPDX-License-Identifier: MPL-2.0
//! The pdf process as a program (Linux, ADR-0016): `idris-pdf-worker`,
//! started per request with the PDF on stdin and the reply on stdout.

use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use crate::protocol::{self, Op, Reply, Request};
use crate::{Input, Limits, PdfError};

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
        crate::answer(op, &self.limits, &outcome?)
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

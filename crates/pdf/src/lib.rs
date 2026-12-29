// SPDX-License-Identifier: MPL-2.0
//! Idris pdf: the core's side of PDF parsing. PDFium runs only in a separate
//! process (DECISION §42, ADR-0016); this crate starts it, gives it the PDF,
//! bounds its time and the size of its answer, and checks the answer. It does
//! not link PDFium: the process is `idris-pdf-worker`.
//!
//! - Linux and other desktops: [`PdfProcess`] starts the program
//!   `idris-pdf-worker`.
//! - Android: [`android::PdfService`] binds a new isolated service per
//!   request through an [`android::Launcher`] the application provides.
//!
//! Both check the same reply ([`protocol::decode_reply`]). A crash, hang or
//! garbage answer of the process is an [`PdfError`] for the caller, never a
//! failure of the core.

// Also in tests on Linux: the core's side needs only POSIX calls, and a fake
// launcher stands in for the service (ADR-0016).
#[cfg(any(target_os = "android", all(test, target_os = "linux")))]
pub mod android;
#[cfg(not(target_os = "android"))]
mod process;
pub mod protocol;

use std::fs::File;
use std::time::Duration;

#[cfg(not(target_os = "android"))]
pub use process::PdfProcess;
use protocol::{Malformed, Op, Reply};
pub use protocol::{PageSize, PdfFailure, ProcessLimits, Raster, Unavailable};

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
                // within the 2 GiB of the process; files are not limited
                // on Linux (on Android the service reads them into memory
                // too, so this bounds them there).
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
    /// Bytes in memory; the process reads them from a pipe (Android: a
    /// socket, written without SIGPIPE).
    Bytes(&'a [u8]),
}

/// Why a request gave no answer.
#[derive(Debug)]
pub enum PdfError {
    /// The process could not be started (Android: the service not bound).
    Spawn(std::io::Error),
    /// The process did not finish within [`Limits::timeout`] and was killed
    /// (Android: unbound, and the system ends it).
    Timeout,
    /// The process ended without a complete answer or with a non-zero
    /// status: a crash, a signal, a limit.
    Crashed(std::process::ExitStatus),
    /// Android: the process closed its reply before a complete answer — a
    /// crash, a signal, a limit; the core does not see its exit status.
    Ended,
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
    /// The process could not be waited for (its exit was not ours to see;
    /// Android: reading its reply failed).
    Wait(std::io::Error),
}

/// The operations, the same on every platform: `run` does one request.
macro_rules! operations {
    () => {
        /// The size of every page, in their order; empty for a document without
        /// pages.
        pub fn info(&self, pdf: $crate::Input) -> Result<Vec<$crate::PageSize>, $crate::PdfError> {
            match self.run(pdf, $crate::protocol::Op::Info)? {
                $crate::protocol::Reply::Info(pages) => Ok(pages),
                _ => Err($crate::PdfError::Malformed(
                    $crate::protocol::Malformed::Body,
                )),
            }
        }

        /// Page `page` (from 1) no wider than `width` and no higher than
        /// `max_height` pixels.
        pub fn render(
            &self,
            pdf: $crate::Input,
            page: u32,
            width: u32,
            max_height: u32,
        ) -> Result<$crate::Raster, $crate::PdfError> {
            let op = $crate::protocol::Op::Render {
                page,
                width,
                max_height,
            };
            match self.run(pdf, op)? {
                $crate::protocol::Reply::Render(r) => Ok(r),
                _ => Err($crate::PdfError::Malformed(
                    $crate::protocol::Malformed::Body,
                )),
            }
        }

        /// The text layer of page `page` (from 1).
        pub fn text(&self, pdf: $crate::Input, page: u32) -> Result<String, $crate::PdfError> {
            match self.run(pdf, $crate::protocol::Op::Text { page })? {
                $crate::protocol::Reply::Text(t) => Ok(t),
                _ => Err($crate::PdfError::Malformed(
                    $crate::protocol::Malformed::Body,
                )),
            }
        }
    };
}
pub(crate) use operations;

/// A request the core does not send: page 0, a raster side of 0 or above
/// the limit.
fn rejected(limits: &Limits, op: Op) -> bool {
    let side = 1..=limits.max_raster_side;
    match op {
        Op::Info => false,
        Op::Text { page } => page == 0,
        Op::Render {
            page,
            width,
            max_height,
        } => page == 0 || !side.contains(&width) || !side.contains(&max_height),
    }
}

/// The checked answer to `op`, from all the bytes the process wrote.
fn answer(op: Op, limits: &Limits, buf: &[u8]) -> Result<Reply, PdfError> {
    match protocol::decode_reply(op, limits.max_text, buf) {
        Ok(Reply::Failed(f)) => Err(PdfError::Pdf(f)),
        Ok(Reply::Unavailable(u)) => Err(PdfError::Unavailable(u)),
        Ok(reply) => Ok(reply),
        Err(m) => Err(PdfError::Malformed(m)),
    }
}

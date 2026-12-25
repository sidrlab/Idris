// SPDX-License-Identifier: MPL-2.0
//! `idris-pdf-worker <pdfium> <memory> <cpu> <input> <op> [args]` — the pdf
//! process on Linux (ADR-0016; arguments: `idris_pdf::protocol::Request`).
//! Reads the PDF from stdin, writes one reply to stdout, exits 0 once the
//! reply is written.

use std::io::Write;
use std::process::ExitCode;

use idris_pdf::protocol::{Reply, Unavailable, encode_reply};

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let reply = serve(&args);
    let mut out = std::io::stdout().lock();
    match out
        .write_all(&encode_reply(&reply))
        .and_then(|()| out.flush())
    {
        Ok(()) => ExitCode::SUCCESS,
        Err(_) => ExitCode::FAILURE,
    }
}

#[cfg(not(target_os = "linux"))]
fn serve(_: &[std::ffi::OsString]) -> Reply {
    // No sandbox here, so no parsing (ADR-0016).
    Reply::Unavailable(Unavailable::Sandbox)
}

#[cfg(target_os = "linux")]
fn serve(args: &[std::ffi::OsString]) -> Reply {
    use std::fs::File;
    use std::io::Read;
    use std::os::fd::AsFd;

    use idris_pdf::protocol::{PdfFailure, Request};
    use idris_pdf_worker::{engine, sandbox};
    use pdfium_render::prelude::Pdfium;

    let Some(req) = Request::from_args(args) else {
        return Reply::Unavailable(Unavailable::BadRequest);
    };
    // Before anything else opens a descriptor (sandbox.rs).
    match sandbox::close_inherited_descriptors() {
        Ok(()) => {}
        Err(sandbox::SandboxError::ExtraDescriptor) => {
            return Reply::Unavailable(Unavailable::ExtraDescriptor);
        }
        Err(_) => return Reply::Unavailable(Unavailable::Sandbox),
    }
    // Loading needs the file system, so it comes before the sandbox; the
    // library is ours (pinned build), the document is not read yet.
    let Ok(bindings) = Pdfium::bind_to_library(&req.pdfium) else {
        return Reply::Unavailable(Unavailable::Library);
    };
    if sandbox::enter(&req.limits).is_err() {
        return Reply::Unavailable(Unavailable::Sandbox);
    }
    let pdfium = Pdfium::new(bindings);
    let Ok(input) = std::io::stdin()
        .as_fd()
        .try_clone_to_owned()
        .map(File::from)
    else {
        return Reply::Unavailable(Unavailable::Input);
    };
    // The core opens the file read-only (ADR-0016); a writable descriptor
    // would let the process change the file, so it is refused.
    let Ok(flags) = rustix::fs::fcntl_getfl(&input) else {
        return Reply::Unavailable(Unavailable::Input);
    };
    if flags & rustix::fs::OFlags::RWMODE != rustix::fs::OFlags::RDONLY {
        return Reply::Unavailable(Unavailable::Input);
    }
    match input.metadata() {
        // A file: PDFium reads only what it needs.
        Ok(m) if m.is_file() => {
            engine::run_loaded(pdfium.load_pdf_from_reader(input, None), req.op)
        }
        Ok(_) => {
            let mut bytes = Vec::new();
            if input
                .take(req.limits.input + 1)
                .read_to_end(&mut bytes)
                .is_err()
            {
                return Reply::Unavailable(Unavailable::Input);
            }
            if bytes.len() as u64 > req.limits.input {
                return Reply::Failed(PdfFailure::InputTooLarge);
            }
            engine::run_loaded(pdfium.load_pdf_from_byte_slice(&bytes, None), req.op)
        }
        Err(_) => Reply::Unavailable(Unavailable::Input),
    }
}

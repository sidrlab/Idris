// SPDX-License-Identifier: MPL-2.0
//! The operations of the pdf process on one document, the same on every
//! platform. Everything here runs on untrusted input inside the sandbox.

use idris_pdf::protocol::{Op, PageSize, PdfFailure, Raster, Reply};
use pdfium_render::prelude::*;

fn failure(e: PdfiumError) -> PdfFailure {
    match e {
        PdfiumError::PdfiumLibraryInternalError(e) => match e {
            PdfiumInternalError::FileError => PdfFailure::File,
            PdfiumInternalError::FormatError => PdfFailure::Format,
            PdfiumInternalError::PasswordError => PdfFailure::Password,
            PdfiumInternalError::SecurityError => PdfFailure::Security,
            PdfiumInternalError::PageError => PdfFailure::Page,
            PdfiumInternalError::Unknown => PdfFailure::Unknown,
        },
        _ => PdfFailure::Unknown,
    }
}

/// Runs `op` on an opened document.
pub fn run(doc: &PdfDocument, op: Op) -> Reply {
    match op_result(doc, op) {
        Ok(reply) => reply,
        Err(f) => Reply::Failed(f),
    }
}

/// Runs `op` on the result of opening a document.
pub fn run_loaded(doc: Result<PdfDocument, PdfiumError>, op: Op) -> Reply {
    match doc {
        Ok(doc) => run(&doc, op),
        Err(e) => Reply::Failed(failure(e)),
    }
}

fn page<'a>(doc: &'a PdfDocument, number: u32) -> Result<PdfPage<'a>, PdfFailure> {
    let count = doc.pages().len();
    match i32::try_from(number) {
        Ok(n) if (1..=count).contains(&n) => doc.pages().get(n - 1).map_err(failure),
        _ => Err(PdfFailure::NoSuchPage),
    }
}

fn op_result(doc: &PdfDocument, op: Op) -> Result<Reply, PdfFailure> {
    match op {
        Op::Info => {
            let sizes = doc.pages().page_sizes().map_err(failure)?;
            Ok(Reply::Info(
                sizes
                    .iter()
                    .map(|r| PageSize {
                        width_pt: r.width().value,
                        height_pt: r.height().value,
                    })
                    .collect(),
            ))
        }
        Op::Render {
            page: n,
            width,
            max_height,
        } => {
            let page = page(doc, n)?;
            let (Ok(w), Ok(h)) = (i32::try_from(width), i32::try_from(max_height)) else {
                return Err(PdfFailure::Unknown);
            };
            let config = PdfRenderConfig::new()
                .set_target_width(w)
                .set_maximum_width(w)
                .set_maximum_height(h);
            let bitmap = page.render_with_config(&config).map_err(failure)?;
            let (w, h) = (bitmap.width(), bitmap.height());
            let rgba = bitmap.as_rgba_bytes();
            match (u32::try_from(w), u32::try_from(h)) {
                (Ok(w), Ok(h)) if rgba.len() as u64 == 4 * u64::from(w) * u64::from(h) => {
                    Ok(Reply::Render(Raster {
                        width: w,
                        height: h,
                        rgba,
                    }))
                }
                _ => Err(PdfFailure::Unknown),
            }
        }
        Op::Text { page: n } => {
            let page = page(doc, n)?;
            let text = page.text().map_err(failure)?;
            Ok(Reply::Text(text.all()))
        }
    }
}

// SPDX-License-Identifier: MPL-2.0
//! Idris pdf process: PDFium on untrusted PDF, outside the core (DECISION §42,
//! ADR-0016). On Linux it is the program `idris-pdf-worker`, which the core
//! starts per request through `idris_pdf::PdfProcess`; the core's own crates
//! never link this one.

pub mod engine;
#[cfg(target_os = "linux")]
pub mod sandbox;

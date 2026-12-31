// SPDX-License-Identifier: MPL-2.0
//! Shared by the tests of the pdf process: paths, a process with test
//! limits, and a writer of small PDFs (DECISION §42: the tests generate their
//! PDF inputs; nothing generated is kept in git).
#![allow(dead_code, reason = "each test program uses a part of it")]

use std::path::PathBuf;
use std::time::Duration;

use idris_pdf::{Limits, PdfProcess, ProcessLimits};

pub fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The pinned PDFium of `tools/fetch-pdfium.sh`, or `IDRIS_PDFIUM`.
pub fn pdfium() -> PathBuf {
    let path = std::env::var_os("IDRIS_PDFIUM").map_or_else(
        || root().join("target/pdfium/linux-x64/lib/libpdfium.so"),
        PathBuf::from,
    );
    path.canonicalize()
        .unwrap_or_else(|_| panic!("no PDFium at {}: run tools/fetch-pdfium.sh", path.display()))
}

pub fn worker() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_idris-pdf-worker"))
}

pub const PAIR: &str = "fixtures/source/islamhouse-2832482";

pub fn pair_pdf() -> PathBuf {
    root()
        .join(PAIR)
        .join("facsimile/ar-almuqadimat-alajrumia.pdf")
}

pub fn limits() -> Limits {
    Limits {
        timeout: Duration::from_secs(10),
        process: ProcessLimits {
            memory: 1 << 30,
            cpu_seconds: 10,
            input: 64 << 20,
        },
        max_raster_side: 4096,
        max_text: 4 << 20,
    }
}

pub fn process() -> PdfProcess {
    PdfProcess::new(worker(), pdfium(), limits())
}

/// A PDF of `objects` numbered from 1, the first the catalog, with a correct
/// cross-reference table.
pub fn pdf(objects: &[Vec<u8>]) -> Vec<u8> {
    let mut out = b"%PDF-1.7\n%\xe2\xe3\xcf\xd3\n".to_vec();
    let mut offsets = Vec::new();
    for (i, body) in objects.iter().enumerate() {
        offsets.push(out.len());
        out.extend(format!("{} 0 obj\n", i + 1).as_bytes());
        out.extend(body);
        out.extend(b"\nendobj\n");
    }
    let xref = out.len();
    out.extend(format!("xref\n0 {}\n0000000000 65535 f \n", objects.len() + 1).as_bytes());
    for o in offsets {
        out.extend(format!("{o:010} 00000 n \n").as_bytes());
    }
    out.extend(
        format!(
            "trailer\n<< /Size {} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n",
            objects.len() + 1
        )
        .as_bytes(),
    );
    out
}

pub fn obj(s: &str) -> Vec<u8> {
    s.as_bytes().to_vec()
}

pub fn stream(dict: &str, data: &[u8]) -> Vec<u8> {
    let mut o = format!("<< {dict} /Length {} >>\nstream\n", data.len()).into_bytes();
    o.extend(data);
    o.extend(b"\nendstream");
    o
}

/// A valid PDF: `pages` pages of 200 × 200 pt, each with one line of text in
/// the standard Helvetica (PDFium has it built in).
pub fn valid(pages: usize) -> Vec<u8> {
    let kids: Vec<String> = (0..pages).map(|i| format!("{} 0 R", 4 + 2 * i)).collect();
    let mut objects = vec![
        obj("<< /Type /Catalog /Pages 2 0 R >>"),
        obj(&format!(
            "<< /Type /Pages /Kids [{}] /Count {pages} >>",
            kids.join(" ")
        )),
        obj("<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>"),
    ];
    for i in 0..pages {
        objects.push(obj(&format!(
            "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 200 200] \
             /Resources << /Font << /F1 3 0 R >> >> /Contents {} 0 R >>",
            5 + 2 * i
        )));
        objects.push(stream(
            "",
            format!("BT /F1 12 Tf 20 100 Td (Page {}) Tj ET", i + 1).as_bytes(),
        ));
    }
    pdf(&objects)
}

/// xorshift64*: a fixed sequence, so every run tests the same inputs.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed.max(1))
    }

    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn byte(&mut self) -> u8 {
        self.next().to_le_bytes()[0]
    }

    pub fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % n as u64).unwrap()
    }
}

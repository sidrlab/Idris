// SPDX-License-Identifier: MPL-2.0
//! Generated broken PDFs through the real pdf process (#75): whatever PDFium
//! does with them — an error, a crash, a hang — the core gets a typed error
//! and goes on working (ADR-0016).
#![cfg(target_os = "linux")]

mod common;

use std::collections::BTreeMap;
use std::fs::File;
use std::sync::Mutex;

use common::{Rng, limits, obj, pair_pdf, pdf, pdfium, process, stream, valid, worker};
use idris_pdf::{Input, PdfError, PdfFailure, PdfProcess, Unavailable};

/// The broken inputs: name and bytes.
fn cases() -> Vec<(String, Vec<u8>)> {
    let good = valid(3);
    let mut cases: Vec<(String, Vec<u8>)> = vec![
        ("valid".into(), good.clone()),
        ("empty".into(), vec![]),
        ("not a PDF".into(), b"hello, world".to_vec()),
        ("header only".into(), b"%PDF-1.7\n".to_vec()),
    ];
    for k in 1..48 {
        let at = good.len() * k / 48;
        cases.push((format!("truncated at {at}"), good[..at].to_vec()));
    }
    let mut rng = Rng::new(0x1d215);
    for i in 0..160 {
        let mut b = good.clone();
        for _ in 0..1 + rng.below(16) {
            let at = rng.below(b.len());
            b[at] = rng.next() as u8;
        }
        cases.push((format!("bytes changed, run {i}"), b));
    }
    let page = |contents: &str, extra: &str| {
        obj(&format!(
            "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 200 200] {extra} /Contents {contents} >>"
        ))
    };
    let catalog = obj("<< /Type /Catalog /Pages 2 0 R >>");
    let pages1 = obj("<< /Type /Pages /Kids [3 0 R] /Count 1 >>");
    let structural: Vec<(&str, Vec<u8>)> = vec![
        ("nesting 100000 deep", {
            let deep = format!(
                "<< /Type /Catalog /Pages 2 0 R /X {} >>",
                "[".repeat(100_000)
            );
            pdf(&[
                obj(&deep),
                pages1.clone(),
                page("4 0 R", ""),
                stream("", b""),
            ])
        }),
        ("nesting 100000 deep, closed", {
            let deep = format!(
                "<< /Type /Catalog /Pages 2 0 R /X {}{} >>",
                "[".repeat(100_000),
                "]".repeat(100_000)
            );
            pdf(&[
                obj(&deep),
                pages1.clone(),
                page("4 0 R", ""),
                stream("", b""),
            ])
        }),
        (
            "page count 2^31-1",
            pdf(&[
                catalog.clone(),
                obj("<< /Type /Pages /Kids [3 0 R] /Count 2147483647 >>"),
                page("4 0 R", ""),
                stream("", b""),
            ]),
        ),
        (
            "page tree cycle",
            pdf(&[
                catalog.clone(),
                obj("<< /Type /Pages /Kids [2 0 R 3 0 R] /Count 2 >>"),
                obj("<< /Type /Pages /Parent 2 0 R /Kids [2 0 R] /Count 1 >>"),
            ]),
        ),
        (
            "reference cycle as length",
            pdf(&[
                catalog.clone(),
                pages1.clone(),
                page("4 0 R", ""),
                obj("<< /Length 5 0 R >>\nstream\nBT ET\nendstream"),
                obj("6 0 R"),
                obj("5 0 R"),
            ]),
        ),
        (
            "stream length 999999999",
            pdf(&[
                catalog.clone(),
                pages1.clone(),
                page("4 0 R", ""),
                obj("<< /Length 999999999 >>\nstream\nBT ET\nendstream"),
            ]),
        ),
        (
            "image 60000 x 60000",
            pdf(&[
                catalog.clone(),
                pages1.clone(),
                page("4 0 R", "/Resources << /XObject << /Im1 5 0 R >> >>"),
                stream("", b"q 200 0 0 200 0 0 cm /Im1 Do Q"),
                stream(
                    "/Type /XObject /Subtype /Image /Width 60000 /Height 60000 \
                 /BitsPerComponent 8 /ColorSpace /DeviceRGB",
                    &[0x80; 64],
                ),
            ]),
        ),
        (
            "200000 saves without restore",
            pdf(&[
                catalog.clone(),
                pages1.clone(),
                page("4 0 R", ""),
                stream("", "q ".repeat(200_000).as_bytes()),
            ]),
        ),
        (
            "Flate stream of noise",
            pdf(&[
                catalog.clone(),
                pages1.clone(),
                page("4 0 R", ""),
                stream("/Filter /FlateDecode", &{
                    let mut r = Rng::new(7);
                    (0..4096).map(|_| r.next() as u8).collect::<Vec<u8>>()
                }),
            ]),
        ),
        ("all offsets wrong", {
            let mut b = valid(2);
            let x = b.windows(4).position(|w| w == b"xref").unwrap();
            for c in &mut b[x..] {
                if c.is_ascii_digit() {
                    *c = b'7';
                }
            }
            b
        }),
        ("bogus encryption", {
            let b = valid(1);
            let s = String::from_utf8_lossy(&b).replace(
                "/Root 1 0 R",
                "/Root 1 0 R /Encrypt << /Filter /Standard /V 99 /R 99 /O (x) /U (y) /P -1 >>",
            );
            s.into_bytes()
        }),
        (
            "5000 pages sharing one page object",
            pdf(&[
                catalog.clone(),
                obj(&format!(
                    "<< /Type /Pages /Kids [{}] /Count 5000 >>",
                    vec!["3 0 R"; 5000].join(" ")
                )),
                page("4 0 R", ""),
                stream("", b"BT ET"),
            ]),
        ),
    ];
    cases.extend(structural.into_iter().map(|(n, b)| (n.to_string(), b)));
    cases
}

fn kind(r: &Result<(), PdfError>) -> String {
    match r {
        Ok(()) => "ok".into(),
        Err(PdfError::Pdf(f)) => format!("pdf {f:?}"),
        Err(PdfError::Crashed(s)) => format!("crashed {s}"),
        Err(e) => format!("{e:?}"),
    }
}

/// Each case through info, raster of page 1 and text of page 1, in parallel.
/// Allowed: an answer, a PDFium error, a crash, a timeout. Not allowed: a
/// malformed or oversized answer from our own process, or a refusal to
/// start, which would mean the process or its sandbox is broken.
#[test]
fn broken_pdfs_do_not_break_the_core() {
    let p = process();
    let cases = cases();
    let results = Mutex::new(Vec::new());
    let next = Mutex::new(0usize);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get().min(8));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                loop {
                    let i = {
                        let mut n = next.lock().unwrap();
                        *n += 1;
                        *n - 1
                    };
                    let Some((name, bytes)) = cases.get(i) else {
                        break;
                    };
                    let input = || Input::Bytes(bytes);
                    let ops = [
                        ("info", p.info(input()).map(drop)),
                        ("render", p.render(input(), 1, 300, 300).map(drop)),
                        ("text", p.text(input(), 1).map(drop)),
                    ];
                    for (op, r) in ops {
                        results
                            .lock()
                            .unwrap()
                            .push((name.clone(), op, kind(&r), r));
                    }
                }
            });
        }
    });
    let results = results.into_inner().unwrap();
    let mut by_kind = BTreeMap::<String, usize>::new();
    for (name, op, k, r) in &results {
        *by_kind.entry(k.clone()).or_default() += 1;
        assert!(
            matches!(
                r,
                Ok(()) | Err(PdfError::Pdf(_) | PdfError::Crashed(_) | PdfError::Timeout)
            ),
            "{name}, {op}: {k}"
        );
    }
    println!("{} cases × 3 operations: {by_kind:?}", cases.len());
    // Non-vacuity: the valid PDF passes and PDFium rejects some input.
    assert!(
        results
            .iter()
            .filter(|r| r.0 == "valid")
            .all(|r| r.3.is_ok())
    );
    assert!(by_kind.get("pdf Format").is_some_and(|n| *n > 0));
    // The core still works after all of them.
    let r = p.render(Input::File(File::open(pair_pdf()).unwrap()), 3, 200, 400);
    assert!(r.is_ok(), "{r:?}");
}

#[test]
fn the_memory_limit_holds() {
    // 64 MiB of address space and a 4096 × 4096 raster (64 MiB of pixels):
    // the bitmap cannot be allocated. PDFium may fail or the process may die;
    // it may not answer with a raster.
    let mut l = limits();
    l.process.memory = 64 << 20;
    let p = PdfProcess::new(worker(), pdfium(), l);
    let r = p.render(Input::Bytes(&valid(1)), 1, 4096, 4096);
    assert!(
        matches!(r, Err(PdfError::Pdf(_) | PdfError::Crashed(_))),
        "{r:?}"
    );
    // The same request within the default limit gives a raster.
    assert!(
        process()
            .render(Input::Bytes(&valid(1)), 1, 4096, 4096)
            .is_ok()
    );
}

#[test]
fn input_on_a_pipe_is_bounded() {
    let mut l = limits();
    l.process.input = 100;
    let p = PdfProcess::new(worker(), pdfium(), l);
    let r = p.info(Input::Bytes(&valid(1)));
    assert!(
        matches!(r, Err(PdfError::Pdf(PdfFailure::InputTooLarge))),
        "{r:?}"
    );
}

#[test]
fn a_missing_library_is_reported() {
    let p = PdfProcess::new(worker(), "/nonexistent/libpdfium.so".into(), limits());
    let r = p.info(Input::Bytes(&valid(1)));
    assert!(
        matches!(r, Err(PdfError::Unavailable(Unavailable::Library))),
        "{r:?}"
    );
}

#[test]
fn a_writable_input_is_refused() {
    // The core hands the file over read-only (ADR-0016); a writable
    // descriptor would let the process change it.
    let path = std::env::temp_dir().join(format!("idris-pdf-rw-{}.pdf", std::process::id()));
    std::fs::write(&path, valid(1)).unwrap();
    let open = |write| {
        std::fs::OpenOptions::new()
            .read(true)
            .write(write)
            .open(&path)
            .unwrap()
    };
    let p = process();
    let r = p.info(Input::File(open(true)));
    assert!(
        matches!(r, Err(PdfError::Unavailable(Unavailable::Input))),
        "{r:?}"
    );
    assert_eq!(p.info(Input::File(open(false))).unwrap().len(), 1);
    assert_eq!(std::fs::read(&path).unwrap(), valid(1));
    std::fs::remove_file(&path).unwrap();
}

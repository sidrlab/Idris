// SPDX-License-Identifier: MPL-2.0
//! F-019 (A1-r5 review, step 08): which PDF sheet the pdf process opens for a
//! model PageIdx. A synthetic PDF of N sheets, each with its own width, gray
//! fill and text "S<k>" (k is the 0-based leaf index), so every answer names
//! the sheet it came from. Copy into crates/pdf-worker/tests/ of a clean copy
//! of efea310 and run `cargo test -p idris-pdf-worker --test f019_pages`.
#![cfg(target_os = "linux")]

mod common;

use common::{obj, pdf, process, stream};
use idris_pdf::protocol::MAX_PAGES;
use idris_pdf::{Input, PdfError, PdfFailure};

const N: usize = 7;

fn gray(k: usize) -> u8 {
    (20 + 30 * k) as u8
}

fn width_pt(k: usize) -> f32 {
    (100 + 20 * k) as f32
}

/// Sheet k: MediaBox width 100 + 20k pt, filled with gray(k), text "S<k>".
fn sheets() -> Vec<u8> {
    let kids: Vec<String> = (0..N).map(|i| format!("{} 0 R", 4 + 2 * i)).collect();
    let mut objects = vec![
        obj("<< /Type /Catalog /Pages 2 0 R >>"),
        obj(&format!("<< /Type /Pages /Kids [{}] /Count {N} >>", kids.join(" "))),
        obj("<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>"),
    ];
    for k in 0..N {
        objects.push(obj(&format!(
            "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {} 100] \
             /Resources << /Font << /F1 3 0 R >> >> /Contents {} 0 R >>",
            width_pt(k),
            5 + 2 * k
        )));
        let g = f32::from(gray(k)) / 255.0;
        objects.push(stream(
            "",
            format!(
                "{g:.6} g 0 0 {w} 100 re f 0 g BT /F1 10 Tf 2 2 Td (S{k}) Tj ET",
                w = width_pt(k)
            )
            .as_bytes(),
        ));
    }
    pdf(&objects)
}

/// The 0-based leaf a raster came from: by its top-left pixel (the fill).
fn leaf_of_raster(rgba: &[u8]) -> Option<usize> {
    (0..N).find(|&k| rgba[0].abs_diff(gray(k)) <= 2)
}

/// The 0-based leaf a text layer came from.
fn leaf_of_text(t: &str) -> Option<usize> {
    (0..N).find(|&k| t.trim() == format!("S{k}"))
}

/// The adapter F-019 asks for: model PageIdx (u64, 0-based) to the page
/// number of the pdf process (u32, from 1), defined only inside the document.
fn to_process(g: u64, count: u32) -> Option<u32> {
    let n = u32::try_from(g.checked_add(1)?).ok()?;
    (n <= count).then_some(n)
}

fn from_process(n: u32) -> Option<u64> {
    n.checked_sub(1).map(u64::from)
}

#[test]
fn info_lists_sheets_in_leaf_order() {
    let pdf = sheets();
    let sizes = process().info(Input::Bytes(&pdf)).unwrap();
    assert_eq!(sizes.len(), N);
    for (k, s) in sizes.iter().enumerate() {
        assert!((s.width_pt - width_pt(k)).abs() < 0.01, "leaf {k}: {s:?}");
    }
    println!("info: {:?}", sizes.iter().map(|s| s.width_pt).collect::<Vec<_>>());
}

#[test]
fn direct_and_converted_page_index() {
    let pdf = sheets();
    let p = process();
    for g in [0usize, N / 2, N - 1] {
        // Converted: PageIdx g -> process page g + 1.
        let n = to_process(g as u64, N as u32).unwrap();
        let r = p.render(Input::Bytes(&pdf), n, 32, 32).unwrap();
        let t = p.text(Input::Bytes(&pdf), n).unwrap();
        println!(
            "PageIdx {g}: render({n}) -> leaf {:?}, text({n}) -> leaf {:?}",
            leaf_of_raster(&r.rgba),
            leaf_of_text(&t)
        );
        assert_eq!(leaf_of_raster(&r.rgba), Some(g));
        assert_eq!(leaf_of_text(&t), Some(g));

        // Direct: PageIdx g passed as the process page number.
        let direct = p.render(Input::Bytes(&pdf), g as u32, 32, 32);
        match &direct {
            Ok(r) => println!("PageIdx {g}: render({g}) -> Ok, leaf {:?}", leaf_of_raster(&r.rgba)),
            Err(e) => println!("PageIdx {g}: render({g}) -> Err({e:?})"),
        }
        if g == 0 {
            assert!(matches!(direct, Err(PdfError::Rejected)));
        } else {
            // Success, and the sheet before the anchored one.
            assert_eq!(leaf_of_raster(&direct.unwrap().rgba), Some(g - 1));
        }
    }
}

#[test]
fn edges_and_widths() {
    let pdf = sheets();
    let p = process();
    let last = p.render(Input::Bytes(&pdf), N as u32, 32, 32).unwrap();
    assert_eq!(leaf_of_raster(&last.rgba), Some(N - 1));
    for n in [N as u32 + 1, i32::MAX as u32, i32::MAX as u32 + 1, u32::MAX] {
        let e = p.render(Input::Bytes(&pdf), n, 32, 32);
        println!("render({n}) -> {:?}", e.as_ref().map(|_| "Ok"));
        assert!(matches!(e, Err(PdfError::Pdf(PdfFailure::NoSuchPage))));
    }
    // A u64 PageIdx narrowed by `as u32` wraps onto a real sheet.
    let wrapped = ((1u64 << 32) + 2) as u32;
    assert_eq!(wrapped, 2);
    assert_eq!(to_process((1u64 << 32) + 1, N as u32), None);
    assert_eq!(to_process(u64::MAX, u32::MAX), None);
    assert_eq!(to_process(N as u64, N as u32), None);
}

#[test]
fn conversion_is_a_bijection_on_every_admitted_document() {
    // Every page count the protocol admits, every leaf.
    for count in [1u32, 2, N as u32, MAX_PAGES] {
        for g in 0..u64::from(count) {
            let n = to_process(g, count).unwrap();
            assert!((1..=count).contains(&n));
            assert_eq!(from_process(n), Some(g));
        }
        assert_eq!(to_process(u64::from(count), count), None);
    }
    assert_eq!(from_process(0), None);
}

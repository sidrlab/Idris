// SPDX-License-Identifier: MPL-2.0
//! The pdf process on the P0-source pair: pages, raster, and the check of
//! the PDFium text layer against the verified TextRevision (spike P0 risk 5,
//! ADR-0016).
#![cfg(target_os = "linux")]

mod common;

use std::fs::File;

use common::{PAIR, pair_pdf, process, root};
use idris_pdf::{Input, PdfError, PdfFailure};

#[test]
fn pages_of_the_pair() {
    let p = process();
    let from_file = p
        .info(Input::File(File::open(pair_pdf()).unwrap()))
        .unwrap();
    let bytes = std::fs::read(pair_pdf()).unwrap();
    let from_bytes = p.info(Input::Bytes(&bytes)).unwrap();
    assert_eq!(from_file, from_bytes);
    assert_eq!(from_file.len(), 30, "manifest.json: pages 30");
    // A4; the pages of the pair differ in height by up to 0.12 pt.
    for s in &from_file {
        assert!(
            (s.width_pt - 595.32).abs() < 0.5 && (s.height_pt - 841.92).abs() < 0.5,
            "{s:?}"
        );
    }
}

#[test]
fn raster_of_a_page() {
    let p = process();
    let r = p
        .render(Input::File(File::open(pair_pdf()).unwrap()), 3, 800, 4096)
        .unwrap();
    // A4 is 1 : 1.4142; the width is the bound.
    assert_eq!((r.width, r.height), (800, 1132));
    assert_eq!(r.rgba.len(), 800 * 1132 * 4);
    // Not blank: the page has dark text on white.
    let dark = r.rgba.chunks(4).filter(|px| px[0] < 100).count();
    assert!(dark > 1000, "dark pixels: {dark}");
    // The height bound applies too.
    let r = p
        .render(Input::File(File::open(pair_pdf()).unwrap()), 3, 800, 500)
        .unwrap();
    assert!(r.height <= 500 && r.width < 800, "{r:?}");
}

#[test]
fn pages_outside_the_document() {
    let p = process();
    let open = || Input::File(File::open(pair_pdf()).unwrap());
    assert!(matches!(
        p.text(open(), 31),
        Err(PdfError::Pdf(PdfFailure::NoSuchPage))
    ));
    assert!(matches!(p.text(open(), 0), Err(PdfError::Rejected)));
    assert!(matches!(
        p.render(open(), 1, 0, 10),
        Err(PdfError::Rejected)
    ));
    assert!(matches!(
        p.render(open(), 1, 10, 4097),
        Err(PdfError::Rejected)
    ));
}

/// Arabic letters of the transcription's convention (Q29): U+0621–U+064A
/// without tatweel; vowel marks, digits, punctuation and spaces dropped.
fn letters(s: &str) -> Vec<char> {
    s.chars()
        .filter(|c| matches!(c, '\u{0621}'..='\u{063A}' | '\u{0641}'..='\u{064A}'))
        .collect()
}

fn edit_distance(a: &[char], b: &[char]) -> usize {
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.iter().enumerate() {
        let mut cur = vec![i + 1; b.len() + 1];
        for (j, y) in b.iter().enumerate() {
            cur[j + 1] = (prev[j] + usize::from(x != y))
                .min(prev[j + 1] + 1)
                .min(cur[j] + 1);
        }
        prev = cur;
    }
    prev[b.len()]
}

/// Letters in common regardless of order (multiset intersection).
fn common_letters(a: &[char], b: &[char]) -> usize {
    let mut count = std::collections::HashMap::<char, i64>::new();
    for c in a {
        *count.entry(*c).or_default() += 1;
    }
    b.iter()
        .filter(|c| {
            let n = count.entry(**c).or_default();
            *n -= 1;
            *n >= 0
        })
        .count()
}

/// Spike P0 risk 5: is the PDFium text layer of a PDF from another generator
/// (the pair is not Typst) the text of the page? Compared per page with the
/// verified TextRevision `letters`, at the letter level of the pair (Q29).
#[test]
fn text_layer_of_the_pair() {
    let manifest: serde_json::Value =
        serde_json::from_slice(&std::fs::read(root().join(PAIR).join("manifest.json")).unwrap())
            .unwrap();
    let rev = manifest["text_revisions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["id"] == "letters")
        .unwrap();
    let text: Vec<char> =
        std::fs::read_to_string(root().join(PAIR).join(rev["path"].as_str().unwrap()))
            .unwrap()
            .chars()
            .collect();
    let p = process();
    let (mut exact, mut same_letters, mut total, mut dist, mut shared) = (0, 0, 0, 0, 0);
    let mut rows = Vec::new();
    for span in rev["page_anchors"]["spans"].as_array().unwrap() {
        let page = u32::try_from(span["page"].as_u64().unwrap()).unwrap();
        let place = |key| usize::try_from(span[key].as_u64().unwrap()).unwrap();
        let (a, b) = (place("start"), place("end"));
        let want = letters(&text[a..b].iter().collect::<String>());
        let got = letters(
            &p.text(Input::File(File::open(pair_pdf()).unwrap()), page)
                .unwrap(),
        );
        let d = edit_distance(&got, &want);
        let c = common_letters(&got, &want);
        exact += usize::from(got == want);
        same_letters += usize::from(c == want.len() && got.len() == want.len());
        total += want.len();
        dist += d;
        shared += c;
        rows.push(format!(
            "page {page:2}: letters {:4} / {:4}, in common {:4}, edit distance {:4}",
            got.len(),
            want.len(),
            c,
            d
        ));
    }
    println!("{}", rows.join("\n"));
    println!(
        "pages {}: equal {exact}, same letters in another order {same_letters}; \
         letters {total}, in common {shared}, edit distance {dist}",
        rows.len()
    );
    // The result recorded in ADR-0016 for PDFium chromium/8179: almost all
    // letters are there, in an order that is not the text's. A new PDFium
    // build (#84) changes these numbers and the record with them.
    assert_eq!(rows.len(), 27);
    assert_eq!((exact, same_letters), (0, 0));
    assert_eq!((total, shared, dist), (8059, 7931, 4378));
}

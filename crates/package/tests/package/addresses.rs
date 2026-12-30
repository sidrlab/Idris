// SPDX-License-Identifier: MPL-2.0
//! The addresses of docs/specs/book-package-examples.md. Its numbers come from a program
//! in Python, not from this crate.

use idris_codec::{content_address, write_anchor};
use idris_core::{AnchorId, FacId, PageIdx, ReviewerId};
use idris_evidence_core::{Anchor, AnchorStatus};
use idris_package::Package;
use serde_json::json;

use crate::{ANCHORS, Book, assert_starts, edited, pair};

fn package(book: &Book) -> Package {
    book.read().unwrap()
}

fn aids(book: &Book) -> Vec<AnchorId> {
    package(book).anchors().iter().map(|a| a.aid).collect()
}

/// Page 12 of the pair is the tenth span.
const PAGE_12: usize = 9;

#[test]
fn the_revision_and_the_file() {
    let book = pair();
    let package = package(&book);
    assert_starts(package.obj().0, "398a542c");
    assert_eq!(package.fac(), FacId(package.obj().0));
    assert_starts(package.rev().0, "f890fe4c");
    assert_eq!(package.digest(), content_address(book.json().as_bytes()));
}

#[test]
fn the_anchors() {
    let package = package(&pair());
    let anchors = package.anchors();
    assert_eq!(anchors.len(), 27);
    for a in anchors {
        assert_eq!(
            (a.rev, a.fac, a.st),
            (package.rev(), package.fac(), AnchorStatus::Verified)
        );
        assert_eq!((a.basis.method, a.basis.reviewer), (1, Some(ReviewerId(1))));
        assert_starts(a.basis.prov.0, "fc779e91");
        assert_eq!(a.aid.0, write_anchor(a).address);
    }
    let shown = |a: &Anchor| (a.page, a.label.iter().collect::<String>(), a.off, a.len);
    assert_eq!(shown(&anchors[0]), (PageIdx(2), "٢".to_owned(), 0, 409));
    assert_starts(anchors[0].aid.0, "66c3782f");
    assert_eq!(
        shown(&anchors[PAGE_12]),
        (PageIdx(11), "١١".to_owned(), 4521, 590)
    );
    assert_starts(anchors[PAGE_12].aid.0, "c8dc40f2");
}

/// The address that the first Anchor would have if its page were not counted from 0.
#[test]
fn a_page_of_the_package_counts_from_1() {
    let book = edited(|b| b.at(ANCHORS)["spans"][0]["page"] = 4.into());
    assert_starts(aids(&book)[0].0, "1cdcf958");
}

#[test]
fn a_wrong_page_changes_the_address_of_its_anchor_alone() {
    let wrong = edited(|b| {
        let span = &mut b.at(ANCHORS)["spans"][PAGE_12];
        span["page"] = 13.into();
        span["label"] = "١٢".into();
    });
    let (right, wrong) = (aids(&pair()), aids(&wrong));
    assert_starts(wrong[PAGE_12].0, "285225a0");
    assert_eq!(right[..PAGE_12], wrong[..PAGE_12]);
    assert_eq!(right[PAGE_12 + 1..], wrong[PAGE_12 + 1..]);
}

#[test]
fn a_page_in_two_spans() {
    let split = edited(|b| {
        let spans = b.at(ANCHORS)["spans"].as_array_mut().unwrap();
        spans[PAGE_12]["end"] = 4621.into();
        spans.insert(
            PAGE_12 + 1,
            json!({"page": 12, "start": 4621, "end": 5111, "label": "١١"}),
        );
    });
    let aids = aids(&split);
    assert_starts(aids[PAGE_12].0, "f28d71b5");
    assert_starts(aids[PAGE_12 + 1].0, "0d990203");
}

/// Another version of the package with the same pages: only its digest is another one.
#[test]
fn the_address_of_an_anchor_does_not_name_the_package() {
    let (book, other) = (
        pair(),
        edited(|b| b.at("/package")["attribution"] = "م".into()),
    );
    assert_eq!(aids(&book), aids(&other));
    assert_ne!(package(&book).digest(), package(&other).digest());
}

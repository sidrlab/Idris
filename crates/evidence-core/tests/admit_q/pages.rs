// SPDX-License-Identifier: MPL-2.0
//! QS6: cover and used of Def. 10.2 over the Anchors that are verified, not
//! revoked, of the revision of the Entry and of the facsimile asked, and that
//! overlap the span 100..104.

use idris_core::*;
use idris_evidence_core::*;

use crate::world::*;

const NO_PAGE: Result<QuoteOut, QuoteRefusal> = Err(QuoteRefusal::UnverifiedPage);

fn with(anchors: Vec<Anchor>) -> World {
    let mut w = world();
    w.m.anchors = anchors;
    w.ask_page(false);
    w
}

fn aids<const N: usize>(ns: [u64; N]) -> Vec<AnchorId> {
    ns.map(aid).to_vec()
}

#[test]
fn a_page_is_not_claimed_unless_asked() {
    let mut w = with(vec![anchor(1, 100, 4, 7)]);
    w.s.preq = None;
    assert_eq!(w.admit().expect("a quote").page, PageState::NoClaim);
}

#[test]
fn a_verified_page_names_the_facsimile_asked() {
    let page = PageState::Verified {
        fac: fac(40),
        pages: vec![PageIdx(7)],
        anchors: aids([1]),
    };
    for fallback in [false, true] {
        let mut w = with(vec![anchor(1, 100, 4, 7)]);
        w.ask_page(fallback);
        assert_eq!(w.admit().expect("a quote").page, page);
    }
}

#[test]
fn neighbouring_equal_pages_are_merged_and_a_return_is_kept() {
    let w = with(vec![
        anchor(1, 100, 1, 1),
        anchor(2, 101, 1, 1),
        anchor(3, 102, 1, 2),
        anchor(4, 103, 1, 1),
    ]);
    assert_eq!(w.verified(), (vec![1, 2, 1], aids([1, 2, 3, 4])));
}

#[test]
fn page_zero_is_a_page() {
    let w = with(vec![anchor(1, 100, 2, 0), anchor(2, 102, 2, 1)]);
    assert_eq!(w.verified(), (vec![0, 1], aids([1, 2])));
}

#[test]
fn pages_follow_the_text_and_not_the_order_of_the_anchors() {
    let w = with(vec![anchor(1, 102, 50, 5), anchor(2, 50, 52, 6)]);
    assert_eq!(w.verified(), (vec![6, 5], aids([1, 2])));
}

#[test]
fn overlapping_anchors_that_agree_support_the_page() {
    let w = with(vec![anchor(1, 90, 13, 7), anchor(2, 101, 10, 7)]);
    assert_eq!(w.verified(), (vec![7], aids([1, 2])));
}

#[test]
fn anchors_are_listed_by_address_and_once() {
    // 256 and 1 differ in the order of their first and of their last bytes.
    let w = with(
        [256, 3, 1, 256, 2, 1]
            .map(|n| anchor(n, 100, 4, 7))
            .to_vec(),
    );
    assert_eq!(w.verified(), (vec![7], aids([1, 2, 3, 256])));
}

#[test]
fn anchors_that_differ_only_in_the_first_byte_of_the_address_are_both_listed() {
    let mut far = digest(1);
    far.0[0] = 1;
    let far = AnchorId(far);
    let mut w = with(vec![anchor(1, 100, 4, 7), anchor(1, 100, 4, 7)]);
    w.m.anchors[0].aid = far;
    w.pi.rva = vec![(far, Time(60))];
    assert_eq!(w.verified(), (vec![7], vec![aid(1), far]));
    assert_eq!(w.vu(), 60);
}

#[test]
fn a_position_without_an_anchor_leaves_the_page_unverified() {
    let gaps = [
        vec![],
        vec![anchor(1, 101, 3, 7)],
        vec![anchor(1, 100, 3, 7)],
        vec![anchor(1, 100, 1, 7), anchor(2, 102, 2, 7)],
    ];
    for anchors in gaps {
        let mut w = with(anchors);
        assert_eq!(w.admit(), NO_PAGE, "{:?}", w.m.anchors);
        w.ask_page(true);
        let q = w.admit().expect("a quote");
        assert_eq!(q.page, PageState::TextOnly { fac: fac(40) });
    }
}

#[test]
fn anchors_that_name_different_pages_of_one_position_leave_it_unverified() {
    for anchors in [
        vec![anchor(1, 100, 4, 7), anchor(2, 100, 4, 8)],
        vec![anchor(1, 100, 4, 7), anchor(2, 103, 9, 8)],
        // The first two agree, the third does not.
        vec![
            anchor(1, 100, 4, 7),
            anchor(2, 90, 20, 7),
            anchor(3, 90, 11, 8),
        ],
    ] {
        let mut w = with(anchors);
        assert_eq!(w.admit(), NO_PAGE);
        w.ask_page(true);
        let q = w.admit().expect("a quote");
        assert_eq!(q.page, PageState::TextOnly { fac: fac(40) });
    }
}

#[test]
fn a_disagreement_outside_the_span_does_not_matter() {
    let w = with(vec![anchor(1, 90, 20, 7), anchor(2, 104, 6, 8)]);
    assert_eq!(w.verified(), (vec![7], aids([1])));
}

#[test]
fn only_the_anchors_that_share_a_position_with_the_span_are_listed() {
    let w = with(vec![
        anchor(1, 100, 4, 7),
        anchor(2, 90, 10, 7),
        anchor(3, 90, 11, 7),
        anchor(4, 103, 1, 7),
        anchor(5, 104, 1, 7),
        anchor(6, 0, 1, 7),
        anchor(7, 101, 2, 7),
        anchor(8, 90, 50, 7),
    ]);
    assert_eq!(w.verified(), (vec![7], aids([1, 3, 4, 7, 8])));
}

#[test]
fn an_empty_anchor_neither_supports_a_page_nor_is_listed() {
    // Page 8 of the empty Anchors would contradict page 7.
    let w = with(vec![
        anchor(1, 100, 4, 7),
        anchor(2, 100, 0, 8),
        anchor(3, 102, 0, 8),
        anchor(4, 104, 0, 8),
    ]);
    assert_eq!(w.verified(), (vec![7], aids([1])));
    assert_eq!(with(vec![anchor(2, 100, 0, 8)]).admit(), NO_PAGE);
}

/// What excludes an Anchor from the page, whatever its span.
const EXCLUSIONS: [Change; 5] = [
    ("candidate", |w| w.m.anchors[0].st = AnchorStatus::Candidate),
    ("unavailable", |w| {
        w.m.anchors[0].st = AnchorStatus::Unavailable
    }),
    ("another revision", |w| w.m.anchors[0].rev = rev(11)),
    ("another facsimile", |w| w.m.anchors[0].fac = fac(41)),
    ("revoked now", |w| w.pi.rva.push((aid(1), Time(50)))),
];

#[test]
fn an_excluded_anchor_does_not_support_the_page() {
    for (why, exclude) in EXCLUSIONS {
        let mut w = with(vec![anchor(1, 100, 4, 7)]);
        assert_eq!(w.verified(), (vec![7], aids([1])));
        exclude(&mut w);
        assert_eq!(w.admit(), NO_PAGE, "{why}");
    }
}

#[test]
fn an_excluded_anchor_neither_contradicts_nor_is_listed() {
    for (why, exclude) in EXCLUSIONS {
        let mut w = with(vec![anchor(1, 100, 4, 8), anchor(2, 100, 4, 7)]);
        assert_eq!(w.admit(), NO_PAGE, "{why} before the change");
        exclude(&mut w);
        assert_eq!(w.verified(), (vec![7], aids([2])), "{why}");
    }
}

#[test]
fn an_anchor_supports_the_page_until_its_revocation() {
    let mut w = with(vec![anchor(1, 100, 4, 7)]);
    w.pi.rva = vec![(aid(1), Time(51)), (aid(2), Time(1))];
    assert_eq!(w.verified(), (vec![7], aids([1])));
    assert_eq!(w.vu(), 51);
}

#[test]
fn the_span_of_the_quote_and_not_the_entry_needs_pages() {
    // 101..103 is covered, 100 and 103 are not.
    let mut w = with(vec![anchor(1, 101, 2, 7)]);
    assert_eq!(w.admit(), NO_PAGE);
    (w.s.off, w.s.len) = (1, 2);
    assert_eq!(w.verified(), (vec![7], aids([1])));
}

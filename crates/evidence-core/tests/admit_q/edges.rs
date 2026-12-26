// SPDX-License-Identifier: MPL-2.0
//! The edges of u64. A1-r5 computes in ℕ; here every answer but one is that
//! of ℕ, and the one that is not is a refusal (the first two tests).

use idris_core::*;
use idris_evidence_core::*;

use crate::world::*;

const MAX: u64 = u64::MAX;

#[test]
fn a_span_whose_end_in_the_revision_exceeds_u64_is_refused() {
    let mut w = world();
    // The end 2⁶⁴ − 5 + 4 = 2⁶⁴ − 1 is the last that fits. One further the last
    // scalar still has a position in u64, but the end, 2⁶⁴, does not fit.
    w.entry().base = MAX - 4;
    assert_eq!(w.admit().expect("a quote").aoff, MAX - 4);
    for base in [MAX - 3, MAX] {
        w.entry().base = base;
        for page in [None, Some(false), Some(true)] {
            w.s.preq = page.map(|fallback| PageRequest {
                fac: fac(40),
                fallback,
            });
            assert_eq!(w.admit(), Err(QuoteRefusal::BadSpan), "{base}, {page:?}");
        }
    }
    // Here the start does not fit either.
    (w.s.off, w.s.len) = (1, 1);
    assert_eq!(w.admit(), Err(QuoteRefusal::BadSpan));
}

#[test]
fn the_refusals_before_the_page_come_first_there_too() {
    let cases: [(fn(&mut World), _); 4] = [
        (|w| w.unknown.push(2), QuoteRefusal::UnverifiedBoundary),
        (|w| w.c.sel = Some(rev(11)), QuoteRefusal::ContextMismatch),
        (
            |w| w.pi.rules.push(deny(2, 0, 900)),
            QuoteRefusal::PermissionDenied,
        ),
        (|w| w.pi.rules.clear(), QuoteRefusal::PermissionUnknown),
    ];
    for (fail, reason) in cases {
        let mut w = world();
        // base + off = 2⁶⁴.
        w.entry().base = MAX;
        (w.s.off, w.s.len) = (1, 2);
        fail(&mut w);
        assert_eq!(w.admit(), Err(reason));
    }
}

#[test]
fn pages_are_found_up_to_the_last_position() {
    let mut w = world();
    w.entry().base = MAX - 4;
    w.m.anchors = vec![anchor(1, MAX - 4, 2, 1), anchor(2, MAX - 2, 2, 2)];
    w.ask_page(false);
    assert_eq!(w.verified(), (vec![1, 2], vec![aid(1), aid(2)]));
}

#[test]
fn a_policy_that_ends_beyond_u64_leaves_the_other_limits() {
    let mut w = world();
    (w.pi.iss, w.pi.delta) = (Time(1), MAX);
    *w.rule() = allow(1, 0, 90);
    assert_eq!(w.vu(), 90);
    // The last end a rule can have.
    *w.rule() = allow(1, 0, MAX);
    assert_eq!(w.vu(), MAX);
}

#[test]
fn an_unknown_boundary_is_confirmed_up_to_the_last_position_and_not_beyond() {
    // The end lies at 2⁶⁴ + 3: neither 3 nor 2⁶⁴ − 1 confirms it.
    let mut w = world();
    w.entry().base = MAX;
    w.entry().att = vec![3, MAX];
    w.unknown = vec![5];
    assert_eq!(w.admit(), Err(QuoteRefusal::UnverifiedBoundary));
    // The start lies at 2⁶⁴ − 1, and QS3 accepts it.
    w.unknown = vec![1];
    assert_eq!(w.admit(), Err(QuoteRefusal::BadSpan));
}

#[test]
fn a_window_that_ends_beyond_u64_is_not_at_the_end_of_the_revision() {
    // hi = 2⁶⁴ with the text up to 2⁶⁴ − 1, then hi = 2⁶⁴ + 4 and, without a
    // right context, 2⁶⁴ + 3: neither the wrapped number nor 2⁶⁴ − 1 is the
    // length.
    for (base, cr, wrapped) in [(MAX - 4, ">", 0), (MAX, ">", 4), (MAX, "", 3)] {
        for rlen in [wrapped, MAX] {
            let mut w = world();
            w.entry().base = base;
            w.entry().cr = cr.chars().collect();
            w.entry().rlen = Some(rlen);
            let _ = w.admit();
            let eot: Vec<bool> = w.asked().iter().map(|q| q.2).collect();
            assert_eq!(eot, [false, false], "base {base}, {cr:?}, length {rlen}");
        }
    }
    // The last length that fits.
    let mut w = world();
    w.entry().base = MAX - 5;
    w.entry().rlen = Some(MAX);
    w.admit().expect("a quote");
    assert!(w.asked().iter().all(|q| q.2));
}

#[test]
fn an_anchor_that_ends_beyond_u64_covers_all_positions_from_its_start() {
    let mut w = world();
    w.ask_page(false);
    for anchors in [
        vec![anchor(1, 100, MAX, 7)],
        vec![anchor(1, 50, MAX, 7)],
        vec![anchor(1, 100, 2, 7), anchor(2, 102, MAX, 7)],
    ] {
        let listed = anchors.iter().map(|a| a.aid).collect();
        w.m.anchors = anchors;
        assert_eq!(w.verified(), (vec![7], listed));
    }
    // It starts after the span.
    w.m.anchors = vec![anchor(1, 104, MAX, 7)];
    assert_eq!(w.admit(), Err(QuoteRefusal::UnverifiedPage));
}

#[test]
fn a_span_beyond_u64_is_a_bad_span() {
    let mut w = world();
    for (off, len) in [(MAX, 1), (1, MAX), (MAX, MAX), (1 << 32, 4)] {
        (w.s.off, w.s.len) = (off, len);
        assert_eq!(w.admit(), Err(QuoteRefusal::BadSpan), "({off}, {len})");
    }
}

#[test]
fn moments_are_compared_in_all_their_bits() {
    let mut w = world();
    let late = 1 << 40;
    w.pi.delta = MAX;
    w.t = Time(late + 50);
    *w.rule() = allow(1, late, late + 90);
    w.pi.rvo = vec![(rev(10), Time(late + 60))];
    assert_eq!(w.vu(), late + 60);
}

// SPDX-License-Identifier: MPL-2.0
//! QS3: bstat of Def. 4.2 at both ends of the span, and the window it asks
//! about (Def. 3.2: win = cl ++ txt ++ cr, sot, eot, hi).

use idris_evidence_core::*;

use crate::world::*;

#[test]
fn both_ends_of_the_span_are_asked_about_in_the_window_with_its_context() {
    let mut w = world();
    w.entry().cl = vec!['<', '<'];
    (w.s.off, w.s.len) = (1, 2);
    w.admit().expect("a quote");
    // Position j = |cl| + i of the window for i = off and i = off + len.
    let win: Vec<char> = "<<ABCD>".chars().collect();
    let expected = vec![(win.clone(), false, false, 3), (win, false, false, 5)];
    assert_eq!(w.asked(), expected);
}

/// sot and eot as gbw gets them.
#[track_caller]
fn flags(w: &World) -> (bool, bool) {
    w.admit().expect("a quote");
    let asked = w.asked();
    assert_eq!(asked[0].1, asked[1].1);
    assert_eq!(asked[0].2, asked[1].2);
    (asked[0].1, asked[0].2)
}

#[test]
fn the_window_starts_the_revision_when_its_context_reaches_position_zero() {
    let mut w = world();
    assert_eq!(flags(&w), (false, false));
    w.entry().base = 1;
    assert_eq!(flags(&w), (true, false));
    // Two scalars precede the text and the context has one of them.
    w.entry().base = 2;
    assert_eq!(flags(&w), (false, false));
    // More context than the revision has there; G2 (K3) excludes it.
    w.entry().base = 0;
    assert_eq!(flags(&w), (false, false));
    w.entry().cl = vec![];
    assert_eq!(flags(&w), (true, false));
}

#[test]
fn the_window_ends_the_revision_when_it_reaches_its_known_length() {
    let mut w = world();
    // hi = 100 + 4 + 1.
    for (rlen, eot) in [(104, false), (105, true), (106, false)] {
        w.entry().rlen = Some(rlen);
        assert_eq!(flags(&w), (false, eot), "length {rlen}");
    }
}

#[test]
fn a_cut_at_either_end_is_a_bad_span() {
    for j in [1, 5] {
        let mut w = world();
        w.no = vec![j];
        assert_eq!(w.admit(), Err(QuoteRefusal::BadSpan), "position {j}");
    }
}

#[test]
fn a_cut_at_one_end_is_named_before_an_unknown_other_end() {
    for (no, unknown) in [(1, 5), (5, 1)] {
        let mut w = world();
        (w.no, w.unknown) = (vec![no], vec![unknown]);
        assert_eq!(w.admit(), Err(QuoteRefusal::BadSpan), "no at {no}");
    }
}

#[test]
fn a_cut_inside_the_span_does_not_matter() {
    let mut w = world();
    (w.no, w.unknown) = (vec![2, 4], vec![3]);
    assert!(w.admit().is_ok());
}

#[test]
fn an_unknown_boundary_needs_its_absolute_position_confirmed() {
    // The ends are 0 and 4 in the text, 1 and 5 in the window, 100 and 104 in
    // the revision.
    for (j, position) in [(1, 100), (5, 104)] {
        let mut w = world();
        w.unknown = vec![j];
        w.entry().att = vec![0, 1, 4, 5, 99, 101, 103, 105];
        assert_eq!(w.admit(), Err(QuoteRefusal::UnverifiedBoundary));
        w.entry().att.push(position);
        assert!(w.admit().is_ok(), "position {position}");
    }
}

#[test]
fn each_unknown_end_needs_its_own_confirmation() {
    let mut w = world();
    w.unknown = vec![1, 5];
    for (att, ok) in [
        (vec![100], false),
        (vec![104], false),
        (vec![104, 100], true),
    ] {
        w.entry().att = att;
        assert_eq!(w.admit().is_ok(), ok, "{:?}", w.m.entries[0].att);
    }
}

#[test]
fn a_definite_answer_of_the_oracle_outweighs_a_confirmation() {
    let mut w = world();
    w.no = vec![5];
    w.entry().att = vec![100, 104];
    assert_eq!(w.admit(), Err(QuoteRefusal::BadSpan));
}

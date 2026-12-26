// SPDX-License-Identifier: MPL-2.0
//! QS4 and QS5: the selected revision, the matching of rules (Def. 5.1, 5.2)
//! and the evaluator (Def. 5.3); RevE of QS1.

use idris_core::*;
use idris_evidence_core::*;

use crate::world::*;

const REVOKED: Result<(), QuoteRefusal> = Err(QuoteRefusal::PermissionRevoked);
const DENIED: Result<(), QuoteRefusal> = Err(QuoteRefusal::PermissionDenied);
const UNKNOWN: Result<(), QuoteRefusal> = Err(QuoteRefusal::PermissionUnknown);
const QUOTE: Result<(), QuoteRefusal> = Ok(());

fn answer(w: &World) -> Result<(), QuoteRefusal> {
    w.admit().map(|_| ())
}

fn at(t: u64) -> Time {
    Time(t)
}

#[test]
fn the_selected_revision_must_be_that_of_the_entry() {
    let mut w = world();
    w.c.sel = Some(rev(10));
    assert_eq!(answer(&w), QUOTE);
    w.c.sel = Some(rev(11));
    assert_eq!(answer(&w), Err(QuoteRefusal::ContextMismatch));
}

type Miss = (&'static str, fn(&mut Rule));

/// Each field of a rule set to miss the request: subject 4, revision 10,
/// citation, territory 5, purpose 6, no provider.
const MISSES: [Miss; 12] = [
    ("subj", |r| r.subj = Pat::OneOf(vec![SubjId(5), SubjId(6)])),
    ("obj", |r| r.obj = Pat::OneOf(vec![rev(11), rev(1)])),
    ("op translation", |r| r.op = Op::Translation),
    ("op redistribution", |r| r.op = Op::Redistribution),
    ("ter", |r| r.ter = Pat::OneOf(vec![TerrId(4), TerrId(6)])),
    ("pur", |r| r.pur = Pat::OneOf(vec![PurpId(4), PurpId(5)])),
    ("prv", |r| r.prv = Pat::OneOf(vec![ProvId(0), ProvId(1)])),
    ("subj, empty list", |r| r.subj = Pat::OneOf(vec![])),
    ("obj, empty list", |r| r.obj = Pat::OneOf(vec![])),
    ("ter, empty list", |r| r.ter = Pat::OneOf(vec![])),
    ("pur, empty list", |r| r.pur = Pat::OneOf(vec![])),
    ("prv, empty list", |r| r.prv = Pat::OneOf(vec![])),
];

#[test]
fn an_allow_that_misses_one_field_gives_no_permission() {
    for (field, miss) in MISSES {
        let mut w = world();
        miss(w.rule());
        assert_eq!(answer(&w), UNKNOWN, "{field}");
    }
}

#[test]
fn a_deny_that_misses_one_field_does_not_refuse() {
    for (field, miss) in MISSES {
        let mut w = world();
        w.pi.rules.push(deny(2, 0, 900));
        assert_eq!(answer(&w), DENIED, "{field} before the change");
        miss(&mut w.pi.rules[1]);
        assert_eq!(answer(&w), QUOTE, "{field}");
    }
}

#[test]
fn a_rule_that_lists_the_values_of_the_request_matches() {
    let mut w = world();
    let r = w.rule();
    r.subj = Pat::OneOf(vec![SubjId(9), SubjId(4)]);
    r.obj = Pat::OneOf(vec![rev(10), rev(11)]);
    r.ter = Pat::OneOf(vec![TerrId(1), TerrId(5), TerrId(9)]);
    r.pur = Pat::OneOf(vec![PurpId(6)]);
    assert_eq!(answer(&w), QUOTE);
}

#[test]
fn revisions_are_compared_in_all_their_bytes() {
    // The same low and the same high 8 bytes as revision 10.
    let mut low = [1; 32];
    low[24..].copy_from_slice(&10_u64.to_be_bytes());
    let mut high = [0; 32];
    high[31] = 11;
    let mut w = world();
    w.rule().obj = Pat::OneOf(vec![RevId(Digest(low)), RevId(Digest(high))]);
    assert_eq!(answer(&w), UNKNOWN);
}

#[test]
fn a_rule_is_active_from_its_first_moment_until_before_its_last() {
    let mut w = world();
    *w.rule() = allow(1, 40, 60);
    for (t, expected) in [(39, UNKNOWN), (40, QUOTE), (59, QUOTE), (60, UNKNOWN)] {
        w.t = at(t);
        assert_eq!(answer(&w), expected, "Allow at {t}");
    }
    *w.rule() = allow(1, 0, 900);
    w.pi.rules.push(deny(2, 40, 60));
    for (t, expected) in [(39, QUOTE), (40, DENIED), (59, DENIED), (60, QUOTE)] {
        w.t = at(t);
        assert_eq!(answer(&w), expected, "Deny at {t}");
    }
}

#[test]
fn a_revocation_holds_from_its_very_moment() {
    let evidence = Err(QuoteRefusal::EvidenceRevoked);
    let cases: [(fn(&mut World), _); 3] = [
        (|w| w.pi.rve.push((ev(1), at(50))), evidence),
        (|w| w.pi.rvo.push((rev(10), at(50))), REVOKED),
        (|w| w.pi.rvb.push((BasisId(1), at(50))), REVOKED),
    ];
    for (revoke, refusal) in cases {
        let mut w = world();
        revoke(&mut w);
        for (t, expected) in [(49, QUOTE), (50, refusal), (51, refusal)] {
            w.t = at(t);
            assert_eq!(answer(&w), expected, "at {t}");
        }
    }
}

#[test]
fn any_past_revocation_of_the_same_key_counts() {
    let mut w = world();
    // Another key, a future moment, then the one that holds.
    w.pi.rvo = vec![(rev(11), at(1)), (rev(10), at(60)), (rev(10), at(40))];
    assert_eq!(answer(&w), REVOKED);
}

#[test]
fn a_revocation_of_another_key_does_not_matter() {
    let mut w = world();
    w.pi.rve = vec![(ev(2), at(1))];
    w.pi.rvo = vec![(rev(11), at(1))];
    w.pi.rvb = vec![(BasisId(2), at(1))];
    assert_eq!(answer(&w), QUOTE);
}

#[test]
fn a_deny_outweighs_an_allow_in_any_order() {
    for rules in [
        vec![allow(1, 0, 900), deny(2, 0, 900)],
        vec![deny(2, 0, 900), allow(1, 0, 900)],
        vec![allow(1, 0, 900), deny(2, 0, 900), allow(3, 0, 900)],
    ] {
        let mut w = world();
        w.pi.rules = rules;
        assert_eq!(answer(&w), DENIED);
    }
}

#[test]
fn a_withdrawn_basis_does_not_lift_a_deny() {
    let mut w = world();
    w.pi.rules.push(deny(2, 0, 900));
    w.pi.rvb = vec![(BasisId(2), at(40))];
    assert_eq!(answer(&w), DENIED);
    // Nor does the withdrawn Allow come before the Deny.
    w.pi.rvb = vec![(BasisId(1), at(40))];
    assert_eq!(answer(&w), DENIED);
}

#[test]
fn one_allow_with_a_standing_basis_is_enough() {
    let mut w = world();
    w.pi.rules.push(allow(2, 0, 900));
    for withdrawn in [1, 2] {
        w.pi.rvb = vec![(BasisId(withdrawn), at(40))];
        assert_eq!(answer(&w), QUOTE, "basis {withdrawn}");
    }
    w.pi.rvb = vec![(BasisId(1), at(40)), (BasisId(2), at(40))];
    assert_eq!(answer(&w), REVOKED);
}

#[test]
fn a_withdrawn_permission_is_named_before_a_missing_page() {
    let mut w = world();
    w.pi.rvb = vec![(BasisId(1), at(40))];
    w.ask_page(false);
    assert_eq!(answer(&w), REVOKED);
}

#[test]
fn a_withdrawn_basis_of_a_rule_that_is_not_in_force_is_no_revocation() {
    let mut w = world();
    w.pi.rvb = vec![(BasisId(1), at(40))];
    *w.rule() = allow(1, 60, 900);
    assert_eq!(answer(&w), UNKNOWN);
    *w.rule() = allow(1, 0, 900);
    w.rule().op = Op::Translation;
    assert_eq!(answer(&w), UNKNOWN);
}

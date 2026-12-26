// SPDX-License-Identifier: MPL-2.0
//! The deadline of QS7, leaseQ of Def. 5.4: the least of iss + Δ and the
//! moments of Chg and ChgK after t. In `world` it is 900, the end of the rule;
//! t = 50.

use idris_core::*;
use idris_evidence_core::*;

use crate::world::*;

#[test]
fn the_end_of_the_policy_limits_the_deadline() {
    let mut w = world();
    (w.pi.iss, w.pi.delta) = (Time(10), 800);
    assert_eq!(w.vu(), 810);
}

/// Each source of Chg and ChgK at the moment θ. The request asks for a page
/// that Anchor 1 supports.
const SOURCES: [ChangeAt; 9] = [
    ("until of the rule", |w, x| w.rule().until = x),
    ("from of a future Allow", |w, x| {
        w.pi.rules.push(allow(2, x.0, 950))
    }),
    ("from of a future Deny", |w, x| {
        w.pi.rules.push(deny(2, x.0, 950))
    }),
    ("basis", |w, x| w.pi.rvb.push((BasisId(1), x))),
    ("basis of a future Deny", |w, x| {
        w.pi.rules.push(deny(2, 890, 950));
        w.pi.rvb.push((BasisId(2), x));
    }),
    ("object", |w, x| w.pi.rvo.push((rev(10), x))),
    ("entry", |w, x| w.pi.rve.push((ev(1), x))),
    ("Anchor", |w, x| w.pi.rva.push((aid(1), x))),
    ("policy", |w, x| w.pi.delta = x.0),
];

fn with_page() -> World {
    let mut w = world();
    w.m.anchors = vec![anchor(1, 100, 4, 7)];
    w.ask_page(false);
    w
}

#[test]
fn each_source_of_change_limits_the_deadline() {
    assert_eq!(with_page().vu(), 900);
    for (source, change) in SOURCES {
        // 51 is the first moment after t.
        for x in [51, 300] {
            let mut w = with_page();
            change(&mut w, Time(x));
            assert_eq!(w.vu(), x, "{source} at {x}");
        }
    }
}

#[test]
fn the_earliest_of_two_sources_is_the_deadline() {
    for (i, (first, change_first)) in SOURCES.iter().enumerate() {
        for (second, change_second) in &SOURCES[i + 1..] {
            for (x, y) in [(300, 400), (400, 300)] {
                let mut w = with_page();
                change_first(&mut w, Time(x));
                change_second(&mut w, Time(y));
                assert_eq!(w.vu(), 300, "{first} at {x}, {second} at {y}");
            }
        }
    }
}

#[test]
fn the_earliest_revocation_of_one_key_counts_in_any_order() {
    for moments in [[300, 200, 400], [200, 300, 400], [400, 300, 200]] {
        let mut w = world();
        w.pi.rvo = moments.map(|x| (rev(10), Time(x))).to_vec();
        assert_eq!(w.vu(), 200, "{moments:?}");
    }
}

#[test]
fn moments_up_to_now_do_not_limit_the_deadline() {
    let mut w = world();
    // An Allow from this very moment, one that has ended now, and an Allow
    // whose basis was withdrawn now.
    w.pi.rules = vec![
        allow(1, 50, 900),
        allow(2, 0, 50),
        allow(3, 0, 900),
        allow(4, 0, 900),
    ];
    w.pi.rvb = vec![(BasisId(3), Time(50)), (BasisId(4), Time(40))];
    assert_eq!(w.vu(), 900);
}

#[test]
fn a_rule_that_permits_nothing_now_limits_the_deadline_too() {
    // Chg takes every matching rule: the basis of one that has ended, and the
    // end of one whose basis is withdrawn.
    let mut w = world();
    w.pi.rules.push(allow(2, 0, 40));
    w.pi.rvb = vec![(BasisId(2), Time(300))];
    assert_eq!(w.vu(), 300);

    let mut w = world();
    w.pi.rules.push(allow(2, 0, 300));
    w.pi.rvb = vec![(BasisId(2), Time(40))];
    assert_eq!(w.vu(), 300);
}

#[test]
fn a_policy_that_is_not_fresh_gives_a_quote_with_its_own_end_as_deadline() {
    // Freshness is G4, before QS1: t = 50 is after 0 + 40, then before 60.
    let mut w = world();
    w.pi.delta = 40;
    assert_eq!(w.vu(), 40);
    (w.pi.iss, w.pi.delta) = (Time(60), 100);
    assert_eq!(w.vu(), 160);
}

#[test]
fn a_rule_that_does_not_match_does_not_limit_the_deadline() {
    let mut w = world();
    let mut other = deny(2, 200, 300);
    other.obj = Pat::OneOf(vec![rev(11)]);
    w.pi.rules.push(other);
    w.pi.rvb = vec![(BasisId(2), Time(100))];
    assert_eq!(w.vu(), 900);
}

#[test]
fn a_revocation_of_another_key_does_not_limit_the_deadline() {
    let mut w = with_page();
    w.pi.rvo = vec![(rev(11), Time(100))];
    w.pi.rve = vec![(ev(2), Time(100))];
    w.pi.rvb = vec![(BasisId(2), Time(100))];
    w.pi.rva = vec![(aid(2), Time(100))];
    assert_eq!(w.vu(), 900);
}

#[test]
fn an_anchor_limits_the_deadline_only_when_the_page_is_asked() {
    let mut w = with_page();
    w.pi.rva = vec![(aid(1), Time(300))];
    w.s.preq = None;
    assert_eq!(w.vu(), 900);
}

#[test]
fn every_anchor_of_the_quote_limits_the_deadline() {
    for sooner in [1, 2, 3] {
        let mut w = with_page();
        // All three name page 7: the quote rests on each of them.
        w.m.anchors = [1, 2, 3].map(|n| anchor(n, 100, 4, 7)).to_vec();
        w.pi.rva = [1, 2, 3]
            .map(|n| (aid(n), Time(if n == sooner { 200 } else { 400 })))
            .to_vec();
        assert_eq!(w.vu(), 200, "Anchor {sooner}");
    }
}

#[test]
fn a_quote_without_a_page_is_limited_by_the_anchors_that_did_not_suffice() {
    // Anchor 1 covers half of the span: TextOnly, but as_Q is used(…) all the
    // same.
    let mut w = world();
    w.m.anchors = vec![anchor(1, 100, 2, 7)];
    w.pi.rva = vec![(aid(1), Time(300))];
    w.ask_page(true);
    let q = w.admit().expect("a quote");
    assert_eq!(q.page, PageState::TextOnly { fac: fac(40) });
    assert_eq!(q.vu, Time(300));
}

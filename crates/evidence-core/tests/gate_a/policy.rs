// SPDX-License-Identifier: MPL-2.0
//! G3, wf_Π of Def. 5.4, and G4, t ∈ [iss, iss + Δ).

use idris_core::*;
use idris_evidence_core::*;

use crate::request::*;
use crate::world::{allow, deny};

const MAX: u64 = u64::MAX;

fn with_rules(rules: Vec<Rule>) -> Option<UnitRefusal> {
    let mut x = request();
    x.w.pi.rules = rules;
    x.refusal()
}

#[test]
fn the_number_of_a_rule_may_not_be_repeated() {
    let r = |n| allow(n, 0, 900);
    let invalid = Some(UnitRefusal::InvalidPolicy);
    assert_eq!(with_rules(vec![r(2), r(1), r(3)]), None);
    assert_eq!(with_rules(vec![r(1), r(1)]), invalid);
    assert_eq!(with_rules(vec![r(1), r(2), r(1)]), invalid);
    assert_eq!(with_rules(vec![r(2), r(1), r(1)]), invalid);
    // Another rule under the same number, whatever its effect and operation.
    let index = |n| Rule {
        op: Op::Index,
        ..r(n)
    };
    for other in [deny(1, 5, 6), index(1)] {
        assert_eq!(with_rules(vec![r(1), other.clone()]), invalid);
        assert_eq!(with_rules(vec![other.clone(), r(1)]), invalid);
        assert_eq!(with_rules(vec![other.clone(), other]), invalid);
    }
    let long = |last| with_rules([1, 2, 3, 4, 5, last].map(r).to_vec());
    assert_eq!(long(6), None);
    assert_eq!(long(5), invalid);
    // The number of a basis is another number: two rules may rest on one basis,
    // or a rule on the basis with the number of the next rule.
    let on = |basis, r| Rule {
        basis: BasisId(basis),
        ..r
    };
    assert_eq!(with_rules(vec![r(1), on(1, r(2))]), None);
    assert_eq!(with_rules(vec![on(2, r(1)), r(2)]), None);
    assert_eq!(with_rules(vec![on(5, r(1)), on(6, r(1))]), invalid);
}

#[test]
fn every_rule_is_in_force_at_some_moment() {
    let invalid = Some(UnitRefusal::InvalidPolicy);
    for (from, until, refusal) in [
        (60, 61, None),
        (60, 60, invalid),
        (60, 59, invalid),
        (0, 0, invalid),
        (MAX - 1, MAX, None),
        (MAX, MAX, invalid),
        // Compared in all their bits.
        (1, 1 << 32, None),
        (1 << 32, 1, invalid),
    ] {
        let index = Rule {
            op: Op::Index,
            ..allow(2, from, until)
        };
        for rule in [allow(2, from, until), deny(2, from, until), index] {
            // Among valid rules, at every place.
            for place in 0..5 {
                let mut rules: Vec<Rule> = (3..7).map(|n| allow(n, 0, 900)).collect();
                rules.insert(place, rule.clone());
                assert_eq!(with_rules(rules), refusal, "[{from}, {until}) at {place}");
            }
        }
    }
}

#[test]
fn a_policy_without_rules_is_valid_and_permits_nothing() {
    let mut x = request();
    x.w.pi.rules.clear();
    let ReleaseUnit::Released { items, .. } = x.answer() else {
        panic!("a unit");
    };
    let decision = Err(QuoteRefusal::PermissionUnknown);
    let pid = PropId(8);
    assert_eq!(items, [ReleaseItem::Quote { pid, decision }]);
}

#[test]
fn a_policy_is_fresh_from_iss_to_iss_plus_delta() {
    let (invalid, stale) = (UnitRefusal::InvalidPolicy, UnitRefusal::StalePolicy);
    for (iss, delta, t, refusal) in [
        (50, 1, 49, Some(stale)),
        (50, 1, 50, None),
        (50, 1, 51, Some(stale)),
        (50, 10, 59, None),
        (50, 10, 60, Some(stale)),
        (0, 1, 0, None),
        // No duration.
        (50, 0, 50, Some(invalid)),
        (0, 0, 0, Some(invalid)),
        // The end 2⁶⁴ − 1 is the last that fits; no moment is fresh at it.
        (MAX - 1, 1, MAX - 1, None),
        (MAX - 1, 1, MAX, Some(stale)),
        (0, MAX, MAX - 1, None),
        (0, MAX, MAX, Some(stale)),
        // The end 2⁶⁴, then beyond.
        (MAX, 1, MAX, Some(invalid)),
        (MAX - 1, 2, MAX - 1, Some(invalid)),
        (1, MAX, 50, Some(invalid)),
        (MAX, MAX, MAX, Some(invalid)),
    ] {
        let mut x = request();
        (x.w.pi.iss, x.w.pi.delta, x.w.t) = (Time(iss), delta, Time(t));
        assert_eq!(x.refusal(), refusal, "[{iss}, {iss} + {delta}) at {t}");
    }
}

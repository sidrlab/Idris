// SPDX-License-Identifier: MPL-2.0
//! The first Π, the section «Первая Π» of the contract.

use idris_codec::{read_policy, write_policy};
use idris_core::{BasisId, Digest, Op, PurpId, RuleId, SubjId, TerrId, Time};
use idris_evidence_core::{
    Effect, Graphemes, Manifest, Pat, Policy, ReleaseUnit, RequestContext, Rule, Skeleton,
    UnitRefusal, gate_a,
};
use idris_package::{PolicyRefusal, first_policy};
use serde_json::json;

use crate::{Book, edited, pair};

/// 2027-01-01T00:00:00Z.
const ISS: Time = Time(1_798_761_600_000);
const DAY: u64 = 24 * 60 * 60 * 1000;
const NEVER: u64 = (1 << 63) - 1;

fn policy(book: &Book, iss: Time) -> Result<Policy, PolicyRefusal> {
    first_policy(&book.read().unwrap(), iss)
}

fn operations(book: &Book) -> Vec<(RuleId, Op)> {
    let rules = policy(book, ISS).unwrap().rules;
    rules.iter().map(|r| (r.rid, r.op)).collect()
}

/// The line of rights whose operation is `operation`.
fn line<'a>(book: &'a mut Book, operation: &str) -> &'a mut serde_json::Value {
    let rights = book.at("/rights").as_array_mut().unwrap();
    rights
        .iter_mut()
        .find(|l| l["operation"] == operation)
        .unwrap()
}

#[test]
fn the_policy_of_the_pair() {
    let book = pair();
    let rev = book.read().unwrap().rev();
    let ops = [
        Op::Storage,
        Op::Cache,
        Op::Acquisition,
        Op::Index,
        Op::Offline,
        Op::Citation,
    ];
    let rules = (1..).zip(ops).map(|(rid, op)| Rule {
        rid: RuleId(rid),
        eff: Effect::Allow,
        subj: Pat::Any,
        obj: Pat::OneOf(vec![rev]),
        ter: Pat::Any,
        pur: Pat::OneOf(vec![PurpId(0)]),
        op,
        prv: Pat::Any,
        basis: BasisId(1),
        from: Time(0),
        until: Time(NEVER),
    });
    let pi = policy(&book, ISS).unwrap();
    let expected = Policy {
        pid: pi.pid,
        iss: ISS,
        delta: 30 * DAY,
        rules: rules.collect(),
        rvb: vec![],
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        auth: vec![],
    };
    assert_eq!(pi, expected);
    let object = write_policy(&pi);
    assert_eq!(pi.pid.0, object.address);
    assert_eq!(read_policy(&object.bytes), Some(pi));
}

/// `cache` and `acquisition` go by the line of `storage`. The numbers of the rules that
/// are left stay consecutive.
#[test]
fn an_operation_that_is_not_allowed_has_no_rule() {
    for decision in ["deny", "unknown"] {
        let without = |operation| {
            operations(&edited(|b| {
                line(b, operation)["decision"] = decision.into()
            }))
        };
        let numbered = |ops: &[Op]| {
            (1..)
                .map(RuleId)
                .zip(ops.iter().copied())
                .collect::<Vec<_>>()
        };
        use Op::*;
        assert_eq!(without("storage"), numbered(&[Index, Offline, Citation]));
        assert_eq!(
            without("index"),
            numbered(&[Storage, Cache, Acquisition, Offline, Citation])
        );
        assert_eq!(
            without("offline"),
            numbered(&[Storage, Cache, Acquisition, Index, Citation])
        );
        assert_eq!(
            without("citation"),
            numbered(&[Storage, Cache, Acquisition, Index, Offline])
        );
    }
}

/// The product fulfils `attribution` and `unchanged` and no other condition.
#[test]
fn a_condition_that_the_product_does_not_fulfil_is_refused() {
    let with = |operation, decision: &str, conditions| {
        let book = edited(|b| {
            let line = line(b, operation);
            line["decision"] = decision.into();
            line["conditions"] = conditions;
        });
        policy(&book, ISS).map(|pi| pi.rules.len())
    };
    for operation in ["storage", "index", "offline", "citation"] {
        for foreign in ["no training", "original shown unchanged"] {
            let got = with(operation, "allow", json!(["attribution", foreign]));
            assert_eq!(got, Err(PolicyRefusal::Condition), "{operation}, {foreign}");
        }
        assert_eq!(
            with(operation, "allow", json!(["attribution", "unchanged"])),
            Ok(6)
        );
        // Nothing is allowed, so there is nothing to fulfil.
        assert!(
            with(operation, "deny", json!(["no training"])).is_ok(),
            "{operation}"
        );
    }
    // The product does not do it, whatever its conditions.
    assert_eq!(with("export", "allow", json!(["no training"])), Ok(6));
}

/// iss + Δ below 2⁶³: later moments have no place in the store.
#[test]
fn the_policy_ends_before_2_63() {
    let last = NEVER - 30 * DAY;
    assert_eq!(policy(&pair(), Time(last)).unwrap().iss, Time(last));
    for iss in [last + 1, u64::MAX] {
        assert_eq!(
            policy(&pair(), Time(iss)),
            Err(PolicyRefusal::Moment),
            "{iss}"
        );
    }
}

/// The gate checks WF_Π on an empty manifest and an empty skeleton, as the store does
/// before it publishes.
#[test]
fn the_policy_is_well_formed() {
    struct NoText;
    impl Graphemes for NoText {
        fn boundary(&self, _: &[char], _: bool, _: bool, _: usize) -> Option<bool> {
            None
        }
    }
    let c = RequestContext {
        subj: SubjId(0),
        ter: TerrId(0),
        pur: PurpId(0),
        loc: idris_core::Lang(0),
        sel: None,
    };
    let m = Manifest {
        schema: 1,
        entries: vec![],
        anchors: vec![],
    };
    let sk = Skeleton {
        uid: idris_core::UnitId(0),
        items: vec![],
    };
    let invalid = |pi: &Policy| {
        let unit = gate_a(&NoText, 100, Digest([0; 32]), &m, pi, &c, ISS, Some(&sk));
        unit == ReleaseUnit::Withheld(UnitRefusal::InvalidPolicy)
    };
    let mut pi = policy(&pair(), ISS).unwrap();
    assert!(!invalid(&pi));
    pi.rules[1].rid = pi.rules[0].rid;
    assert!(invalid(&pi), "two rules with one number");
}

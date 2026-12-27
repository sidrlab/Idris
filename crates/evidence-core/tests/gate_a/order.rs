// SPDX-License-Identifier: MPL-2.0
//! The steps G1-G6 in their order: the answer names the first failing one. G5
//! cannot fail: every `RequestContext` is bounded by type.

use idris_core::*;
use idris_evidence_core::*;

use crate::request::*;

type Failure = (&'static str, fn(&mut Request), UnitRefusal);

/// One change per step; they do not undo one another.
const FAILURES: [Failure; 5] = [
    ("G1", |x| x.sk = None, UnitRefusal::MalformedUnit),
    (
        "G2",
        |x| x.w.entry().att = vec![99],
        UnitRefusal::InvalidSnapshot,
    ),
    (
        "G3",
        |x| x.w.rule().until = Time(0),
        UnitRefusal::InvalidPolicy,
    ),
    ("G4", |x| x.w.t = Time(1000), UnitRefusal::StalePolicy),
    ("G6", |x| x.n_max = 0, UnitRefusal::InvalidUnit),
];

#[test]
fn each_failing_step_alone_gives_its_own_reason() {
    assert_eq!(request().refusal(), None);
    for (name, fail, reason) in FAILURES {
        let mut x = request();
        fail(&mut x);
        assert_eq!(x.answer(), ReleaseUnit::Withheld(reason), "{name}");
    }
}

#[test]
fn of_two_failing_steps_the_earlier_one_is_named() {
    for (i, (first, fail_first, reason)) in FAILURES.iter().enumerate() {
        for (second, fail_second, _) in &FAILURES[i + 1..] {
            let mut x = request();
            fail_first(&mut x);
            fail_second(&mut x);
            assert_eq!(x.refusal(), Some(*reason), "{first} and {second}");
        }
    }
}

#[test]
fn from_any_step_on_all_failing_the_reason_is_that_of_the_first() {
    for (i, (name, _, reason)) in FAILURES.iter().enumerate() {
        let mut x = request();
        for (_, fail, _) in &FAILURES[i..] {
            fail(&mut x);
        }
        assert_eq!(x.refusal(), Some(*reason), "from {name}");
    }
}

#[test]
fn a_failing_step_withholds_a_unit_without_items_too() {
    for (name, fail, reason) in &FAILURES[1..4] {
        let mut x = request();
        x.items().clear();
        fail(&mut x);
        assert_eq!(x.refusal(), Some(*reason), "{name}");
    }
}

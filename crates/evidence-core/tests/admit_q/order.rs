// SPDX-License-Identifier: MPL-2.0
//! The steps QS1-QS7 in their order: the answer names the first failing one.

use idris_core::*;
use idris_evidence_core::*;

use crate::world::*;

#[test]
fn a_quote_carries_the_fields_of_the_entry_the_request_and_the_policy() {
    let mut w = world();
    (w.s.off, w.s.len) = (1, 2);
    let q = QuoteOut {
        pid: PropId(8),
        txt: vec!['B', 'C'],
        ev: ev(1),
        off: 1,
        len: 2,
        rev: rev(10),
        obj: ObjId(digest(20)),
        orig: OriginId(digest(30)),
        aoff: 101,
        kid: digest(2),
        ppid: PolicyId(digest(3)),
        page: PageState::NoClaim,
        vu: Time(900),
    };
    assert_eq!(w.admit(), Ok(q));
}

type Failure = (&'static str, fn(&mut World), QuoteRefusal);

/// One change per failing condition, in the order of Def. 10.2 and, inside
/// QS5, of Def. 5.3. The changes do not undo one another. A withdrawn basis is
/// not here: it excludes Unknown (see `policy`).
const FAILURES: [Failure; 10] = [
    ("QS1", |w| w.s.ev = ev(9), QuoteRefusal::MissingEntry),
    (
        "RevE",
        |w| w.pi.rve.extend([(ev(1), Time(40)), (ev(9), Time(40))]),
        QuoteRefusal::EvidenceRevoked,
    ),
    ("QS2", |w| w.s.len = 5, QuoteRefusal::BadSpan),
    // The span starts at position 1 of the window and ends at 5.
    ("QS3 No", |w| w.no.push(5), QuoteRefusal::BadSpan),
    (
        "QS3 Unk",
        |w| w.unknown.push(1),
        QuoteRefusal::UnverifiedBoundary,
    ),
    (
        "QS4",
        |w| w.c.sel = Some(rev(11)),
        QuoteRefusal::ContextMismatch,
    ),
    (
        "QS5 RevO",
        |w| w.pi.rvo.push((rev(10), Time(40))),
        QuoteRefusal::PermissionRevoked,
    ),
    (
        "QS5 Deny",
        |w| w.pi.rules.push(deny(2, 0, 900)),
        QuoteRefusal::PermissionDenied,
    ),
    (
        "QS5 Unknown",
        |w| w.pi.rules.retain(|r| r.eff == Effect::Deny),
        QuoteRefusal::PermissionUnknown,
    ),
    ("QS6", |w| w.ask_page(false), QuoteRefusal::UnverifiedPage),
];

#[test]
fn each_failing_step_alone_gives_its_own_reason() {
    for (name, fail, reason) in FAILURES {
        let mut w = world();
        fail(&mut w);
        assert_eq!(w.admit(), Err(reason), "{name}");
    }
}

#[test]
fn of_two_failing_steps_the_earlier_one_is_named() {
    for (i, (first, fail_first, reason)) in FAILURES.iter().enumerate() {
        for (second, fail_second, _) in &FAILURES[i + 1..] {
            let mut w = world();
            fail_first(&mut w);
            fail_second(&mut w);
            assert_eq!(w.admit(), Err(*reason), "{first} and {second}");
        }
    }
}

#[test]
fn when_every_step_fails_the_reason_is_that_of_the_first() {
    let mut w = world();
    for (_, fail, _) in FAILURES {
        fail(&mut w);
    }
    assert_eq!(w.admit(), Err(QuoteRefusal::MissingEntry));
}

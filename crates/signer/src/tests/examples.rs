// SPDX-License-Identifier: MPL-2.0
//! The examples that the owner agreed on, docs/specs/signer-examples.md, byte by byte. The
//! signed units are those that the tests of `idris-verifier` read: neither the bytes nor
//! the signatures there are of the product.

use idris_codec::{Object, write_skeleton};
use idris_core::*;
use idris_evidence_core::*;

use super::{addressed, digest, hex, policy, record, seed, skeleton, translation, word};
use crate::release::{Prepared, compute};
use crate::{Refusal, Request};

/// The user selected the word and asked for no page.
fn answer(
    key: usize,
    rqid: u8,
    t: u64,
    policy: &Policy,
    skeleton: &[u8],
) -> Result<Prepared, Refusal> {
    let request = Request {
        rqid: digest(rqid),
        // rus
        loc: Lang(0x72_7573),
        rev: RevId(digest(2)),
        aoff: 0,
        len: 3,
        preq: None,
        skeleton,
        entries: &[word()],
        anchors: &[],
    };
    compute(Time(t), policy, &record(key), &request)
}

fn assert_signed(prepared: &Prepared, key: usize, name: &str) {
    let mut lines = include_str!("../../../verifier/tests/units/signed.txt").lines();
    let line = lines.find(|line| line.split(' ').next() == Some(name));
    let [_, su, signature] = line.unwrap().split(' ').collect::<Vec<_>>()[..] else {
        panic!("{name}");
    };
    assert_eq!(prepared.su, hex(su), "{name}");
    assert_eq!(seed(key).sign(&prepared.su)[..], hex(signature), "{name}");
}

#[track_caller]
fn assert_starts(object: &Object, start: &str) {
    assert_eq!(object.address.0[..4], hex(start));
}

#[test]
fn a_quote() {
    let prepared = answer(0, 7, 1000, &policy(5000), &skeleton(vec![])).unwrap();
    assert_signed(&prepared, 0, "quote");
    assert_starts(&prepared.manifest, "f65755b9");
}

#[test]
fn a_quote_after_the_key_was_replaced() {
    let prepared = answer(1, 8, 1500, &policy(5000), &skeleton(vec![])).unwrap();
    assert_signed(&prepared, 1, "quote-again");
}

#[test]
fn a_policy_that_is_not_fresh() {
    let prepared = answer(0, 7, 1000, &policy(500), &skeleton(vec![])).unwrap();
    assert_signed(&prepared, 0, "stale-policy");
}

/// The deadline of the unit that answers two quotes of the same word, `first` and `second`,
/// from the entries `entries`.
fn deadline(policy: &Policy, entries: &[Entry; 2], [first, second]: [usize; 2]) -> Option<Time> {
    let quote = |pid, i: usize| {
        SkeletonItem::Quote(QuoteItem {
            pid: PropId(pid),
            ev: entries[i].id,
            off: 0,
            len: 3,
            preq: None,
        })
    };
    let items = vec![quote(1, first), quote(2, second)];
    let uid = UnitId(1);
    let request = Request {
        rqid: digest(7),
        loc: Lang(0),
        rev: RevId(digest(2)),
        aoff: 0,
        len: 3,
        preq: None,
        skeleton: &write_skeleton(&Skeleton { uid, items }).unwrap(),
        entries,
        anchors: &[],
    };
    let prepared = compute(Time(1000), policy, &record(0), &request).unwrap();
    prepared.deadline
}

/// The rule ends at 2000, the second entry is revoked at 1500.
#[test]
fn a_released_unit_may_be_signed_until_the_first_of_its_terms() {
    let other = addressed(Entry {
        orig: OriginId(digest(6)),
        ..word()
    });
    let entries = [word(), other];
    let policy = |delta, revoked| Policy {
        rve: vec![(entries[1].id, Time(revoked))],
        ..policy(delta)
    };
    let both = policy(5000, 1500);
    assert_eq!(deadline(&both, &entries, [0, 0]), Some(Time(2000)));
    assert_eq!(deadline(&both, &entries, [0, 1]), Some(Time(1500)));
    assert_eq!(deadline(&both, &entries, [1, 0]), Some(Time(1500)));
    // Π ends first, at 1400.
    let short = policy(900, 1500);
    assert_eq!(deadline(&short, &entries, [0, 1]), Some(Time(1400)));
    // No quote is released, but the reasons hold only while Π is fresh.
    let revoked = policy(5000, 1000);
    assert_eq!(deadline(&revoked, &entries, [1, 1]), Some(Time(5500)));
}

#[test]
fn a_withheld_unit_has_no_deadline() {
    let prepared = answer(0, 7, 1000, &policy(500), &skeleton(vec![])).unwrap();
    assert_eq!(prepared.release.reason, Some(UnitRefusal::StalePolicy));
    assert_eq!(prepared.deadline, None);
}

#[test]
fn a_skeleton_that_cannot_be_read() {
    let mut bytes = skeleton(vec![]);
    bytes.pop();
    let prepared = answer(0, 7, 1000, &policy(5000), &bytes).unwrap();
    assert_eq!(prepared.release.reason, Some(UnitRefusal::MalformedUnit));
    assert_starts(&prepared.manifest, "61dba7f8");
}

#[test]
fn a_translation_beside_a_quote_is_refused_without_a_unit() {
    let refused = answer(0, 7, 1000, &policy(5000), &translation());
    assert!(matches!(refused, Err(Refusal::Translation)));
}

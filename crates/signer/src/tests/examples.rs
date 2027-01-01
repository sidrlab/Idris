// SPDX-License-Identifier: MPL-2.0
//! The examples that the owner agreed on, docs/specs/signer-examples.md, byte by byte. The
//! signed units are those that the tests of `idris-verifier` read: neither the bytes nor
//! the signatures there are of the product.

use idris_codec::{Object, QuoteRequest, write_skeleton};
use idris_core::*;
use idris_evidence_core::*;

use super::{RUSSIAN, anchor, digest, hex, policy, record, seed, skeleton, translation, word};
use crate::Refusal;
use crate::release::{Prepared, compute};

/// The user selected the word and asked for no page.
fn request(key: usize, rqid: u8) -> QuoteRequest {
    let rev = RevId(digest(2));
    QuoteRequest {
        rqid: digest(rqid),
        c: RequestContext {
            subj: record(key).subject(),
            ter: TerrId(0),
            pur: PurpId(0),
            loc: RUSSIAN,
            sel: Some(rev),
        },
        rev,
        aoff: 0,
        len: 3,
        preq: None,
    }
}

/// The store has an Anchor of the word too, and no quote of the examples asks for it.
fn answer(
    key: usize,
    rqid: u8,
    t: u64,
    policy: &Policy,
    skeleton: &[u8],
) -> Result<Prepared, Refusal> {
    let (rq, page) = (&request(key, rqid), &[anchor(2, 6, 0, 3)]);
    compute(Time(t), policy, &record(key), rq, &word(), page, skeleton)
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

/// The deadline of the unit with two quotes of the word, each with its page demanded or without
/// a page.
fn deadline(policy: &Policy, page: &Anchor, paged: [bool; 2]) -> Option<Time> {
    let page_request = PageRequest {
        fac: page.fac,
        fallback: false,
    };
    let quotes = (1..).map(PropId).zip(paged).map(|(pid, paged)| {
        SkeletonItem::Quote(QuoteItem {
            pid,
            ev: word().id,
            off: 0,
            len: 3,
            preq: paged.then_some(page_request),
        })
    });
    let uid = UnitId(1);
    let items = quotes.collect();
    let skeleton = write_skeleton(&Skeleton { uid, items }).unwrap();
    let (key, rq) = (record(0), request(0, 7));
    let anchors = std::slice::from_ref(page);
    let prepared = compute(Time(1000), policy, &key, &rq, &word(), anchors, &skeleton);
    prepared.unwrap().deadline
}

/// The rule ends at 2000, the Anchor of the page is revoked at 1500.
#[test]
fn a_released_unit_may_be_signed_until_the_first_of_its_terms() {
    let page = anchor(2, 6, 0, 3);
    let policy = |delta, revoked| Policy {
        rva: vec![(page.aid, Time(revoked))],
        ..policy(delta)
    };
    let both = policy(5000, 1500);
    assert_eq!(deadline(&both, &page, [false, false]), Some(Time(2000)));
    assert_eq!(deadline(&both, &page, [false, true]), Some(Time(1500)));
    assert_eq!(deadline(&both, &page, [true, false]), Some(Time(1500)));
    // Π ends first, at 1400.
    let short = policy(900, 1500);
    assert_eq!(deadline(&short, &page, [false, true]), Some(Time(1400)));
    // No quote is released, but the reasons hold only while Π is fresh.
    let revoked = policy(5000, 1000);
    assert_eq!(deadline(&revoked, &page, [true, true]), Some(Time(5500)));
    // A quote released beside a withheld one has its term.
    assert_eq!(deadline(&revoked, &page, [true, false]), Some(Time(2000)));
    assert_eq!(deadline(&revoked, &page, [false, true]), Some(Time(2000)));
}

/// As many as a skeleton may have.
#[test]
fn a_unit_of_100_items_is_released() {
    let more = (2..=100).map(PropId).map(|pid| SkeletonItem::Unknown {
        pid,
        tag: 9,
        body: vec![],
    });
    let skeleton = skeleton(more.collect());
    let prepared = answer(0, 7, 1000, &policy(5000), &skeleton).unwrap();
    assert_eq!(prepared.release.reason, None);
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

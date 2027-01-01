// SPDX-License-Identifier: MPL-2.0
//! Tests of the parts that the crate does not export.

mod assemble;
mod device;
mod examples;
mod fields;
mod key;
#[cfg(target_os = "linux")]
mod kwallet;
mod release;
#[cfg(target_os = "linux")]
mod secret_service;
mod seed;

use idris_codec::{read_anchor, release_key_id, write_anchor, write_skeleton};
use idris_core::*;
use idris_evidence_core::*;
use idris_storage::ReleaseKeyRecord;

use crate::Seed;

/// The result is this refusal; neither a unit nor a signature can be printed.
macro_rules! refused {
    ($result:expr, $refusal:pat) => {
        match $result {
            Err($refusal) => (),
            Err(other) => panic!("{other:?}"),
            Ok(_) => panic!("not refused"),
        }
    };
}
use refused;

/// The seeds of the first two vectors of RFC 8032, section 7.1.
const SEEDS: [&str; 2] = [
    "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
    "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
];

/// The language of the interface, rus.
const RUSSIAN: Lang = Lang(0x72_7573);

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// The digest `n` of docs/specs/signer-examples.md: 32 bytes, the last of which is `n`.
fn digest(n: u8) -> Digest {
    let mut d = [0; 32];
    d[31] = n;
    Digest(d)
}

/// The entry with the word of the examples.
fn word() -> Entry {
    addressed(Entry {
        id: EvId(digest(0)),
        rev: RevId(digest(2)),
        rlen: Some(3),
        obj: ObjId(digest(4)),
        base: 0,
        txt: "قلم".chars().collect(),
        cl: vec![],
        cr: vec![],
        att: vec![],
        orig: OriginId(digest(5)),
    })
}

/// `e` with its own address.
fn addressed(e: Entry) -> Entry {
    idris_codec::read_entry(&idris_codec::write_entry(&e).bytes).unwrap()
}

/// A verified Anchor of [off, off + len) of the revision `rev` in the facsimile `fac`.
fn anchor(rev: u8, fac: u8, off: u64, len: u64) -> Anchor {
    addressed_anchor(Anchor {
        aid: AnchorId(digest(0)),
        rev: RevId(digest(rev)),
        off,
        len,
        fac: FacId(digest(fac)),
        page: PageIdx(0),
        label: vec![],
        st: AnchorStatus::Verified,
        basis: AnchorBasis {
            method: 0,
            reviewer: None,
            prov: OriginId(digest(5)),
        },
    })
}

fn addressed_anchor(a: Anchor) -> Anchor {
    read_anchor(&write_anchor(&a).bytes).unwrap()
}

fn seed(key: usize) -> Seed {
    Seed::from_slice(&hex(SEEDS[key])).unwrap()
}

fn record(key: usize) -> ReleaseKeyRecord {
    let public = seed(key).public();
    ReleaseKeyRecord {
        key_id: release_key_id(&public),
        public,
    }
}

/// The policy 9 allows the citation until 2000 and is fresh in [500, 500 + `delta`).
fn policy(delta: u64) -> Policy {
    Policy {
        pid: PolicyId(digest(9)),
        iss: Time(500),
        delta,
        rules: vec![Rule {
            rid: RuleId(1),
            eff: Effect::Allow,
            subj: Pat::Any,
            obj: Pat::Any,
            ter: Pat::Any,
            pur: Pat::Any,
            op: Op::Citation,
            prv: Pat::Any,
            basis: BasisId(1),
            from: Time(0),
            until: Time(2000),
        }],
        rvb: vec![],
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        auth: vec![],
    }
}

/// The policy of the examples, issued a moment later: another revision.
fn next_policy() -> Policy {
    Policy {
        iss: Time(501),
        ..policy(5000)
    }
}

/// The skeleton of the unit 1 with the word as its item 1 and with `more`.
fn skeleton(more: Vec<SkeletonItem>) -> Vec<u8> {
    let mut items = vec![SkeletonItem::Quote(QuoteItem {
        pid: PropId(1),
        ev: word().id,
        off: 0,
        len: 3,
        preq: None,
    })];
    items.extend(more);
    let uid = UnitId(1);
    write_skeleton(&Skeleton { uid, items }).unwrap()
}

/// The same with a request to translate the word as its item 2.
fn translation() -> Vec<u8> {
    let item = SkeletonItem::Unknown {
        pid: PropId(2),
        tag: 9,
        body: 1u64.to_be_bytes().to_vec(),
    };
    let mut bytes = skeleton(vec![item]);
    // The frame of the last item: the tag, the number, the length of the body, the body,
    // 8 bytes each. The tag 1 is ST, and its body names the quote.
    let tag = bytes.len() - 32 + 7;
    assert_eq!(std::mem::replace(&mut bytes[tag], 1), 9);
    bytes
}

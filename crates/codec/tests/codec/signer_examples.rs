// SPDX-License-Identifier: MPL-2.0
//! The examples that the owner agreed on, docs/specs/signer-examples.md, as far as they
//! are about bytes and addresses. The numbers there come from the encoder of the tables,
//! not from this crate.

use idris_codec::*;
use idris_core::*;
use idris_evidence_core::*;

use crate::{assert_object, assert_starts, digest, hex, text};

/// The public keys of the first two vectors of RFC 8032, section 7.1.
const KEYS: [&str; 2] = [
    "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
    "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
];
/// Their subjects, the first 8 bytes of the key_id.
const SUBJECTS: [u64; 2] = [0x4c01_9358_128d_8476, 0x29e5_4d9b_4550_e3d6];

fn key_id(key: usize) -> Digest {
    release_key_id(&hex(KEYS[key]).try_into().unwrap())
}

#[test]
fn the_keys_and_their_subjects() {
    for (key, subject) in SUBJECTS.iter().enumerate() {
        assert_eq!(key_id(key).0[..8], subject.to_be_bytes());
    }
}

#[test]
fn the_constant_digests() {
    let Inputs {
        dpay,
        d_o,
        d_h,
        d_rv,
        d_x,
    } = Inputs::none();
    assert_starts(dpay, "7275f025");
    assert_starts(d_o, "d4311a5e");
    assert_starts(d_h, "3abde6b9");
    assert_starts(d_rv, "e65d6be0");
    assert_starts(d_x, "fa9ff71c");
}

fn context(key: usize) -> RequestContext {
    RequestContext {
        subj: SubjId(SUBJECTS[key]),
        ter: TerrId(0),
        pur: PurpId(0),
        // rus
        loc: Lang(0x72_7573),
        sel: Some(RevId(digest(2))),
    }
}

/// The user selected `len` scalars from the start of the revision 2.
fn request(key: usize, rqid: u64, len: u64) -> Object {
    write_request(&QuoteRequest {
        rqid: digest(rqid),
        c: context(key),
        rev: RevId(digest(2)),
        aoff: 0,
        len,
        preq: None,
    })
}

#[test]
fn a_request() {
    assert_object(&request(0, 7, 3), 195, "e5663a72");
    assert_object(&request(0, 7, 2), 195, "684c4f29");
    assert_object(&request(1, 8, 3), 195, "1e4d1df2");
}

/// The entry with the word, whose address codec-examples.md gives.
fn entry() -> Entry {
    let e = Entry {
        id: EvId(digest(0)),
        rev: RevId(digest(2)),
        rlen: Some(3),
        obj: ObjId(digest(4)),
        base: 0,
        txt: text("قلم"),
        cl: vec![],
        cr: vec![],
        att: vec![],
        orig: OriginId(digest(5)),
    };
    let id = EvId(write_entry(&e).address);
    Entry { id, ..e }
}

fn skeleton() -> Object {
    let sk = Skeleton {
        uid: UnitId(1),
        items: vec![SkeletonItem::Quote(QuoteItem {
            pid: PropId(1),
            ev: entry().id,
            off: 0,
            len: 3,
            preq: None,
        })],
    };
    let sb = write_skeleton(&sk).unwrap();
    assert_eq!(sb.len(), 89);
    skeleton_object(&sb)
}

fn kid() -> Digest {
    let m = Manifest {
        schema: 1,
        entries: vec![entry()],
        anchors: vec![],
    };
    write_manifest(&m).unwrap().address
}

#[test]
fn the_skeleton_and_the_manifest() {
    assert_starts(skeleton().address, "1149b169");
    assert_starts(kid(), "f65755b9");
}

/// The answer of the gate at `t_s`: the word, valid until 2000.
fn quote(key: usize, t_s: u64) -> ReleaseUnit {
    let e = entry();
    ReleaseUnit::Released {
        header: UnitHeader {
            uid: UnitId(1),
            kid: kid(),
            ppid: PolicyId(digest(9)),
            c: context(key),
            at: Time(t_s),
        },
        items: vec![ReleaseItem::Quote {
            pid: PropId(1),
            decision: Ok(QuoteOut {
                pid: PropId(1),
                txt: e.txt,
                ev: e.id,
                off: 0,
                len: 3,
                rev: e.rev,
                obj: e.obj,
                orig: e.orig,
                aoff: 0,
                kid: kid(),
                ppid: PolicyId(digest(9)),
                page: PageState::NoClaim,
                vu: Time(2000),
            }),
        }],
    }
}

/// The unit issued at `t_s` under the policy 9.
fn signed(key: usize, rqid: u64, t_s: u64, unit: ReleaseUnit) -> Object {
    let su = SignedUnit {
        meta: Meta {
            rqid: digest(rqid),
            c: context(key),
            t_s: Time(t_s),
            ppid: PolicyId(digest(9)),
            kid: kid(),
        },
        unit,
        dsk: skeleton().address,
        dreq: request(key, rqid, 3).address,
        inputs: Inputs::none(),
        key_id: key_id(key),
    };
    write_signed_unit(&su).unwrap()
}

#[test]
fn a_signed_quote() {
    assert_object(&signed(0, 7, 1000, quote(0, 1000)), 888, "9e87d1ee");
}

#[test]
fn a_signed_refusal() {
    let stale = ReleaseUnit::Withheld(UnitRefusal::StalePolicy);
    assert_object(&signed(0, 7, 1000, stale), 479, "a351297d");
}

#[test]
fn the_quote_issued_again_under_another_key() {
    assert_object(&signed(1, 8, 1500, quote(1, 1500)), 888, "ac1b49ce");
}

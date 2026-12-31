// SPDX-License-Identifier: MPL-2.0
//! The examples that the owner agreed on, docs/specs/codec-examples.md, in its order.
//! The numbers there come from the encoder of the tables, not from this crate.

use idris_codec::*;
use idris_core::*;
use idris_evidence_core::*;
use sha2::{Digest as _, Sha256};

use crate::limits::{frame, quote_body, skeleton_bytes};
use crate::values::{manifest_empty, policy, policy_operations};
use crate::{assert_object, assert_starts, digest, reference, text};

/// The same object with the number of the scheme 2.
fn of_scheme_2(object: &[u8]) -> Vec<u8> {
    let mut b = object.to_vec();
    let label = usize::from(b[7]);
    let last = 8 + label + 7;
    assert_eq!(b[last], 1);
    b[last] = 2;
    b
}

fn sha256(b: &[u8]) -> Digest {
    Digest(Sha256::digest(b).into())
}

#[test]
fn an_entry_and_its_address() {
    let entry = |txt: &str, orig: u64| {
        write_entry(&Entry {
            id: EvId(digest(0)),
            rev: RevId(digest(2)),
            rlen: Some(3),
            obj: ObjId(digest(4)),
            base: 0,
            txt: text(txt),
            cl: vec![],
            cr: vec![],
            att: vec![],
            orig: OriginId(digest(orig)),
        })
    };
    let object = entry("قلم", 5);
    assert_object(&object, 181, "4c5f3d90");
    assert_object(&entry("قلب", 5), 181, "9b024205");
    assert_object(&entry("قلم", 6), 181, "8bc453e6");
    let other = of_scheme_2(&object.bytes);
    assert_starts(sha256(&other), "fd9cc494");
    assert_eq!(read_entry(&other), None);
}

#[test]
fn skeletons() {
    let quote = |pid| frame(0, pid, &quote_body());
    let paged = |pid| {
        frame(
            0,
            pid,
            &[&quote_body()[..48], &[1], &[5; 32], &[0]].concat(),
        )
    };
    let translation = |body: usize| frame(1, 2, &vec![0; body]);
    let filler = |body: usize| vec![frame(2, 1, &vec![7; body])];
    let check = |frames: &[Vec<u8>], length: usize, expected: &str| {
        let sb = skeleton_bytes(frames);
        assert_eq!(sb.len(), length);
        let answer = match read_skeleton(&sb) {
            SkeletonRead::Malformed => "malformed",
            SkeletonRead::Translation => "translation",
            SkeletonRead::Decoded(sk) => {
                assert_eq!(sk.items.len(), frames.len());
                "decoded"
            }
        };
        assert_eq!(answer, expected, "{length} bytes");
    };
    assert_eq!(read_skeleton(&[]), SkeletonRead::Malformed);
    check(&[], 16, "decoded");
    check(&[quote(1)], 89, "decoded");
    let longer = [skeleton_bytes(&[quote(1)]), vec![0]].concat();
    assert_eq!(read_skeleton(&longer), SkeletonRead::Malformed);
    check(&[quote(1), quote(1)], 162, "decoded");
    check(&[frame(2, 1, &[7])], 41, "decoded");
    check(&[quote(1), translation(8)], 121, "translation");
    check(&[quote(1), translation(7)], 120, "malformed");
    check(&(1..=100).map(paged).collect::<Vec<_>>(), 10_616, "decoded");
    let mut quotes: Vec<_> = (1..=101).map(quote).collect();
    check(&quotes, 7389, "malformed");
    quotes[100] = translation(8);
    check(&quotes, 7348, "malformed");
    check(&filler(65_496), 65_536, "decoded");
    check(&filler(65_497), 65_537, "malformed");
}

#[test]
fn an_empty_manifest() {
    let object = write_manifest(&manifest_empty()).unwrap();
    assert_object(&object, 57, "61dba7f8");
}

#[test]
fn a_stored_skeleton() {
    let sb = skeleton_bytes(&[frame(0, 1, &quote_body())]);
    let object = skeleton_object(&sb);
    assert_object(&object, 130, "13955c86");
    let read = read_skeleton_object(&object.bytes);
    assert_eq!(read, Some((&sb[..], object.address)));
    assert_eq!(read_skeleton_object(&of_scheme_2(&object.bytes)), None);
    assert_eq!(read_skeleton_object(&sb), None);
}

#[test]
fn texts() {
    let read = |b: &[u8]| read_text(b);
    assert_eq!(read(&[]), Some(vec![]));
    let mark = [0xEF, 0xBB, 0xBF, 0xD9, 0x82];
    assert_eq!(read(&mark), Some(vec!['\u{FEFF}', 'ق']));
    assert_eq!(read(&[0x65, 0xCC, 0x81]), Some(vec!['e', '\u{301}']));
    assert_eq!(read(&[0xC3, 0xA9]), Some(vec!['\u{E9}']));
    assert_eq!(read(&[0xD9]), None);
    assert_eq!(read(&[0xC0, 0x80]), None);
    assert_eq!(read(&[0xED, 0xA0, 0x80]), None);
}

#[test]
fn a_policy_is_read() {
    let object = write_policy(&policy());
    let read = read_policy(&object.bytes).unwrap();
    assert_eq!(read.pid.0, sha256(&object.bytes));
    assert_eq!(read_policy(&of_scheme_2(&object.bytes)), None);
    assert_eq!(read_policy(&reference()["anchor"].bytes), None);

    // One rule: the operation is after the head (31 bytes), iss, Δ, the number of
    // rules, the number of the rule, its effect and four patterns.
    let mut one = policy_operations();
    one.rules.drain(..15);
    let mut b = write_policy(&one).bytes;
    let at = 31 + 3 * 8 + 8 + 1 + 4;
    assert_eq!((b[at], read_policy(&b).is_some()), (15, true));
    b[at] = 16;
    assert_eq!(read_policy(&b), None);

    let mut repeated = policy();
    repeated.rules[1].rid = repeated.rules[0].rid;
    let object = write_policy(&repeated);
    let pid = PolicyId(object.address);
    assert_eq!(read_policy(&object.bytes), Some(Policy { pid, ..repeated }));
}

#[test]
fn origins() {
    let import = |facsimile: u64| {
        write_origin(&Origin {
            kind: OriginKind::Anchor,
            method: OriginMethod::PackageImport,
            source: digest(facsimile),
        })
    };
    assert_object(&import(7), 65, "b9a29a84");
    assert_object(&import(8), 65, "f3a88c7d");
    let acquisition = |run: u64, core: &str| {
        write_origin(&Origin {
            kind: OriginKind::Entry,
            method: OriginMethod::Acquisition {
                run,
                core: text(core),
                t: Time(1_798_545_600_000),
            },
            source: digest(2),
        })
    };
    assert_object(&acquisition(1, "0.0.1"), 94, "71816158");
    assert_object(&acquisition(2, "0.0.1"), 94, "7c653761");
    assert_object(&acquisition(1, "0.0.2"), 94, "346eabae");
}

#[test]
fn the_address_of_a_content() {
    let file = "قلم".as_bytes();
    assert_eq!(file.len(), 6);
    assert_starts(sha256(file), "cb8520ad");
    assert_starts(content_address(file), "5ebe65df");
    // The bytes behind that address, put together by hand: with the scheme 2 it would
    // be another one.
    let label = b"idris:e0:content";
    let head = [&16u64.to_be_bytes()[..], label, &1u64.to_be_bytes()].concat();
    let object = [&head[..], &6u64.to_be_bytes(), file].concat();
    assert_eq!(sha256(&object), content_address(file));
    assert_starts(sha256(&of_scheme_2(&object)), "16863337");
    // Of the bytes of an object it is their SHA-256, with nothing before them.
    assert_eq!(object_address(&object), content_address(file));
}

/// The numbers are those of docs/specs/book-package-examples.md too.
#[test]
fn the_address_of_a_text_revision() {
    let of = |obj: u64, text: &str| text_revision_address(ObjId(digest(obj)), text).0;
    assert_starts(of(4, "قلم"), "76836c4d");
    assert_starts(of(5, "قلم"), "832e11ce");
}

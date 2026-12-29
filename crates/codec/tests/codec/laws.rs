// SPDX-License-Identifier: MPL-2.0
//! The laws C1 and C2 of CODEC on random values and on strings a few bytes away from
//! those written. C1: what is written is read as the same value. C2: a string that is
//! read is the one written for what was read.

use idris_codec::*;
use idris_core::{AnchorId, EvId, OriginId, PolicyId};
use idris_evidence_core::{Anchor, Entry, Policy};

use crate::random::Random;

/// Read `b` and write what was read; `None` if `b` is refused. The address in the value
/// read is that of the object written.
pub type Rewrite = fn(b: &[u8]) -> Option<Vec<u8>>;

pub fn entry(b: &[u8]) -> Option<Vec<u8>> {
    let v = read_entry(b)?;
    let object = write_entry(&v);
    assert_eq!(v.id.0, object.address);
    Some(object.bytes)
}

pub fn anchor(b: &[u8]) -> Option<Vec<u8>> {
    let v = read_anchor(b)?;
    let object = write_anchor(&v);
    assert_eq!(v.aid.0, object.address);
    Some(object.bytes)
}

pub fn policy(b: &[u8]) -> Option<Vec<u8>> {
    let v = read_policy(b)?;
    let object = write_policy(&v);
    assert_eq!(v.pid.0, object.address);
    Some(object.bytes)
}

pub fn origin(b: &[u8]) -> Option<Vec<u8>> {
    let (v, id) = read_origin(b)?;
    let object = write_origin(&v);
    assert_eq!(id.0, object.address);
    Some(object.bytes)
}

pub fn stored_skeleton(b: &[u8]) -> Option<Vec<u8>> {
    let (sb, dsk) = read_skeleton_object(b)?;
    let object = skeleton_object(sb);
    assert_eq!(dsk, object.address);
    Some(object.bytes)
}

/// `None` for a translation as well: nothing is read then that could be written.
pub fn skeleton(b: &[u8]) -> Option<Vec<u8>> {
    match read_skeleton(b) {
        SkeletonRead::Decoded(sk) => Some(write_skeleton(&sk).unwrap()),
        SkeletonRead::Malformed | SkeletonRead::Translation => None,
    }
}

const VALUES: usize = 2_000;

#[test]
fn a_value_written_is_read_as_the_same_value() {
    let mut r = Random(1);
    for _ in 0..VALUES {
        let v = r.entry();
        let Object { bytes, address } = write_entry(&v);
        let id = EvId(address);
        assert_eq!(read_entry(&bytes), Some(Entry { id, ..v }));

        let v = r.anchor();
        let Object { bytes, address } = write_anchor(&v);
        let aid = AnchorId(address);
        assert_eq!(read_anchor(&bytes), Some(Anchor { aid, ..v }));

        let v = r.policy();
        let Object { bytes, address } = write_policy(&v);
        let pid = PolicyId(address);
        assert_eq!(read_policy(&bytes), Some(Policy { pid, ..v }));

        let v = r.origin();
        let Object { bytes, address } = write_origin(&v);
        assert_eq!(read_origin(&bytes), Some((v, OriginId(address))));

        let v = r.skeleton();
        let sb = write_skeleton(&v).unwrap();
        assert_eq!(read_skeleton(&sb), SkeletonRead::Decoded(v));
        let Object { bytes, address } = skeleton_object(&sb);
        assert_eq!(read_skeleton_object(&bytes), Some((&sb[..], address)));
    }
}

/// One to three changes: a byte replaced, added or taken away, a part repeated or
/// cut out.
fn changed(r: &mut Random, b: &[u8]) -> Vec<u8> {
    let mut b = b.to_vec();
    for _ in 0..=r.below(3) {
        let i = r.below(b.len());
        let j = i + r.below(b.len() - i + 1).min(9);
        match r.below(6) {
            0 => b[i] = r.next() as u8,
            1 => b[i] = r.below(3) as u8,
            2 => b[i] = b[i].wrapping_add(1),
            3 => b.insert(i, r.below(3) as u8),
            4 => b = [&b[..j], &b[i..]].concat(),
            _ => b = [&b[..i], &b[j..]].concat(),
        }
        if b.is_empty() {
            break;
        }
    }
    b
}

#[test]
fn a_string_that_is_read_is_the_one_written_for_its_value() {
    let mut r = Random(2);
    let (mut read, mut refused) = ([0; 6], [0; 6]);
    for _ in 0..VALUES {
        let sb = write_skeleton(&r.skeleton()).unwrap();
        let strings: [(Vec<u8>, Rewrite); 6] = [
            (write_entry(&r.entry()).bytes, entry),
            (write_anchor(&r.anchor()).bytes, anchor),
            (write_policy(&r.policy()).bytes, policy),
            (write_origin(&r.origin()).bytes, origin),
            (skeleton_object(&sb).bytes, stored_skeleton),
            (sb, skeleton),
        ];
        for (i, (b, rewrite)) in strings.iter().enumerate() {
            for _ in 0..10 {
                let b = changed(&mut r, b);
                match rewrite(&b) {
                    Some(written) => {
                        assert_eq!(written, b);
                        read[i] += 1;
                    }
                    None => refused[i] += 1,
                }
            }
        }
    }
    // Both answers occur often for every type.
    assert!(
        read.iter().chain(&refused).all(|n| *n > VALUES / 2),
        "{read:?} {refused:?}"
    );
}

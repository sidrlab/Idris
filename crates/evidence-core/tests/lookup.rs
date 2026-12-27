// SPDX-License-Identifier: MPL-2.0
//! lookup(M, ev) of A1-r5 Def. 10.1: the first entry e of M.E with e.id = ev,
//! if there is one. Expected positions are written out from the definition.

use idris_core::{Digest, EvId, ObjId, OriginId, RevId};
use idris_evidence_core::gate_parts::lookup;
use idris_evidence_core::{Entry, Manifest};

fn id(byte: u8) -> EvId {
    EvId(Digest([byte; 32]))
}

/// An entry whose every field but `id` depends on `mark`.
fn entry(id: EvId, mark: u8) -> Entry {
    let n = u64::from(mark);
    let c = char::from(mark);
    Entry {
        id,
        rev: RevId(Digest([mark; 32])),
        rlen: Some(1000 + n),
        obj: ObjId(Digest([mark; 32])),
        base: 1 + n,
        txt: vec![c, 'ب'],
        cl: vec![c],
        cr: vec![c, c],
        att: vec![1 + n],
        orig: OriginId(Digest([mark; 32])),
    }
}

fn manifest(entries: Vec<Entry>) -> Manifest {
    Manifest {
        schema: 1,
        entries,
        anchors: vec![],
    }
}

/// The result is the entry at `index` itself, not an equal one elsewhere.
#[track_caller]
fn assert_found_at(ev: EvId, m: &Manifest, index: usize) {
    let found = lookup(ev, m).expect("the entry is in the manifest");
    assert!(
        std::ptr::eq(found, &m.entries[index]),
        "expected entry {index}, got {found:?}"
    );
}

#[test]
fn empty_manifest_has_no_entry() {
    assert_eq!(lookup(id(1), &manifest(vec![])), None);
}

#[test]
fn first_middle_and_last_entries_are_found() {
    let m = manifest(vec![entry(id(1), 11), entry(id(2), 12), entry(id(3), 13)]);
    assert_found_at(id(1), &m, 0);
    assert_found_at(id(2), &m, 1);
    assert_found_at(id(3), &m, 2);
}

#[test]
fn absent_address_is_none() {
    // The bodies carry the bytes of the absent address in rev, obj and orig.
    let m = manifest(vec![entry(id(1), 9), entry(id(2), 9)]);
    assert_eq!(lookup(id(9), &m), None);
}

#[test]
fn addresses_with_equal_low_64_bits_differ() {
    // Big-endian: the low 64 bits are the last 8 bytes.
    let mut other = [7; 32];
    other[..24].fill(8);
    let other = EvId(Digest(other));
    assert_eq!(lookup(id(7), &manifest(vec![entry(other, 1)])), None);
    let m = manifest(vec![entry(other, 1), entry(id(7), 2)]);
    assert_found_at(id(7), &m, 1);
}

#[test]
fn addresses_with_equal_high_64_bits_differ() {
    let mut other = [7; 32];
    other[8..].fill(8);
    let other = EvId(Digest(other));
    assert_eq!(lookup(id(7), &manifest(vec![entry(other, 1)])), None);
    let m = manifest(vec![entry(other, 1), entry(id(7), 2)]);
    assert_found_at(id(7), &m, 1);
}

#[test]
fn every_byte_of_the_address_counts() {
    for i in 0..32 {
        let mut near = [7; 32];
        near[i] ^= 1;
        let m = manifest(vec![entry(EvId(Digest(near)), 1)]);
        assert_eq!(lookup(id(7), &m), None, "byte {i}");
    }
}

#[test]
fn of_two_bodies_under_one_address_the_first_is_returned_whole() {
    // K1 fails on this manifest; Def. 10.1 still fixes the result.
    let m = manifest(vec![
        entry(id(1), 11),
        entry(id(2), 12),
        entry(id(3), 13),
        entry(id(2), 14),
    ]);
    assert_found_at(id(2), &m, 1);
    assert_eq!(lookup(id(2), &m), Some(&entry(id(2), 12)));
}

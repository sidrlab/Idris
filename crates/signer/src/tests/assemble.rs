// SPDX-License-Identifier: MPL-2.0
//! `assemble` of A1-r5 §16.1: what of the store the manifest of a skeleton takes.

use idris_codec::{read_anchor, write_anchor, write_manifest};
use idris_core::*;
use idris_evidence_core::*;

use super::{addressed, digest, word};
use crate::assemble::assemble;

/// An entry of the revision `rev` whose text of ten letters begins at `base`.
fn entry(rev: u8, base: u64) -> Entry {
    addressed(Entry {
        rev: RevId(digest(rev)),
        rlen: None,
        base,
        txt: vec!['ا'; 10],
        ..word()
    })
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

/// The quote [off, off + len) of the text of `ev`, with its page in `fac`.
fn quote(pid: u64, ev: EvId, off: u64, len: u64, fac: Option<u8>) -> SkeletonItem {
    SkeletonItem::Quote(QuoteItem {
        pid: PropId(pid),
        ev,
        off,
        len,
        preq: fac.map(|fac| PageRequest {
            fac: FacId(digest(fac)),
            fallback: true,
        }),
    })
}

fn manifest(items: Vec<SkeletonItem>, entries: &[Entry], anchors: &[Anchor]) -> Manifest {
    let uid = UnitId(1);
    let m = assemble(&Skeleton { uid, items }, entries, anchors);
    // Whatever is assembled has an address.
    assert!(write_manifest(&m).is_some());
    m
}

/// Whether the Anchor [off, off + len) is taken for the quote [q_off, q_off + q_len) of a
/// text that begins at `base`.
#[track_caller]
fn assert_taken(base: u64, (q_off, q_len): (u64, u64), (off, len): (u64, u64), taken: bool) {
    let e = entry(2, base);
    let a = anchor(2, 6, off, len);
    let items = vec![quote(1, e.id, q_off, q_len, Some(6))];
    let m = manifest(items, &[e], std::slice::from_ref(&a));
    let expected = if taken { vec![a] } else { vec![] };
    assert_eq!(m.anchors, expected);
}

#[test]
fn entries_are_those_that_a_quote_names() {
    let [x, y, z] = [entry(1, 0), entry(2, 0), entry(3, 0)];
    let items = vec![
        quote(1, z.id, 0, 1, None),
        quote(2, EvId(digest(99)), 0, 1, Some(6)),
        quote(3, x.id, 0, 1, None),
        quote(4, z.id, 5, 1, None),
        SkeletonItem::Unknown {
            pid: PropId(5),
            tag: 9,
            body: y.id.0.0.to_vec(),
        },
    ];
    let m = manifest(items, &[x.clone(), y, z.clone()], &[]);
    let mut expected = vec![x, z];
    expected.sort_by_key(|e| e.id);
    assert_eq!(m.schema, 1);
    assert_eq!(m.entries, expected);
}

/// The store gives every record twice and in both orders.
#[test]
fn records_ascend_by_address_without_repetition() {
    let mut entries: Vec<Entry> = (0..8).map(|base| entry(2, base)).collect();
    let mut anchors: Vec<Anchor> = (1..9).map(|len| anchor(2, 6, 0, len)).collect();
    let items = || {
        let quotes = (1..).zip(0..8);
        let quotes = quotes.map(|(pid, base)| quote(pid, entry(2, base).id, 0, 10, Some(6)));
        quotes.collect()
    };
    // The quote at the base 0 meets all the Anchors.
    let given = manifest(items(), &entries, &anchors);
    entries.extend_from_within(..);
    anchors.extend_from_within(..);
    entries.reverse();
    anchors.reverse();
    assert_eq!(manifest(items(), &entries, &anchors), given);
    assert_eq!((given.entries.len(), given.anchors.len()), (8, 8));
    assert!(given.entries.is_sorted_by_key(|e| e.id));
    assert!(given.anchors.is_sorted_by_key(|a| a.aid));
}

/// The quote is [15, 19) of the revision.
#[test]
fn an_anchor_is_taken_when_it_shares_a_scalar_with_the_quote() {
    let quote = (5, 4);
    for (anchor, taken) in [
        ((10, 5), false),
        ((10, 6), true),
        ((16, 1), true),
        ((15, 4), true),
        ((0, 100), true),
        ((18, 1), true),
        ((19, 1), false),
        ((17, 0), false),
    ] {
        assert_taken(10, quote, anchor, taken);
    }
}

#[test]
fn an_empty_quote_takes_no_anchor() {
    assert_taken(10, (5, 0), (0, 100), false);
}

#[test]
fn places_beyond_u64_do_not_wrap() {
    // The end of the quote is 2⁶⁴.
    assert_taken(0, (1, u64::MAX), (5, 1), true);
    assert_taken(0, (1, u64::MAX), (0, 1), false);
    // Its start is 2⁶⁴; with a wrapped sum it would be 0.
    assert_taken(1, (u64::MAX, 2), (0, 5), false);
    // The end of the Anchor is beyond 2⁶⁴ too.
    assert_taken(1, (u64::MAX, 2), (u64::MAX, 2), true);
}

#[test]
fn an_anchor_is_taken_only_verified_and_of_the_revision_and_facsimile() {
    let e = entry(2, 0);
    let good = anchor(2, 6, 0, 10);
    let status = |st| {
        addressed_anchor(Anchor {
            st,
            ..anchor(2, 6, 0, 10)
        })
    };
    let anchors = [
        status(AnchorStatus::Candidate),
        status(AnchorStatus::Unavailable),
        anchor(3, 6, 0, 10),
        anchor(2, 7, 0, 10),
        good.clone(),
    ];
    let taken = |fac| {
        let items = vec![quote(1, e.id, 0, 10, fac)];
        manifest(items, std::slice::from_ref(&e), &anchors).anchors
    };
    assert_eq!(taken(Some(6)), [good]);
    assert_eq!(taken(None), []);
}

/// The revision of one quote and the facsimile of another do not make a request.
#[test]
fn an_anchor_answers_one_quote_as_a_whole() {
    let [x, y] = [entry(2, 0), entry(3, 0)];
    let items = vec![
        quote(1, x.id, 0, 10, Some(6)),
        quote(2, y.id, 0, 10, Some(7)),
    ];
    let anchors = [anchor(2, 7, 0, 10), anchor(3, 6, 0, 10)];
    assert_eq!(manifest(items, &[x, y], &anchors).anchors, []);
}

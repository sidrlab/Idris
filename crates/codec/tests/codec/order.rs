// SPDX-License-Identifier: MPL-2.0
//! What has no canonical form is not written: a manifest or the Anchors of a page out
//! of order, a manifest of another scheme.

use idris_codec::{write_manifest, write_signed_unit, write_unit};
use idris_core::{AnchorId, EvId, OriginId};
use idris_evidence_core::{Anchor, Entry, Manifest, PageState};

use crate::digest;
use crate::values::*;

fn of_entries(entries: Vec<Entry>) -> Manifest {
    Manifest {
        entries,
        ..manifest_empty()
    }
}

fn of_anchors(anchors: Vec<Anchor>) -> Manifest {
    Manifest {
        anchors,
        ..manifest_empty()
    }
}

#[test]
fn entries_ascend_strictly() {
    let id = |n, e: Entry| Entry {
        id: EvId(digest(n)),
        ..e
    };
    let [a, b, c] = [1, 2, 256].map(|n| id(n, entry()));
    let written = |l: &[&Entry]| {
        let entries = l.iter().map(|e| (*e).clone()).collect();
        write_manifest(&of_entries(entries)).is_some()
    };
    assert!(written(&[&a, &b, &c]));
    assert!(!written(&[&b, &a]));
    assert!(!written(&[&a, &a]));
    // Only one pair is wrong, the last or the first.
    assert!(!written(&[&a, &c, &b]));
    assert!(!written(&[&b, &a, &c]));
    assert!(!written(&[&a, &b, &b]));
}

/// The encodings are compared, not the addresses: with one address the fields after it
/// decide. Such a pair is written, and G2 answers `invalid_snapshot`.
#[test]
fn entries_with_one_address_ascend_by_their_contents() {
    let (less, greater) = (entry(), entry_again());
    assert_eq!(less.id, greater.id);
    assert!(write_manifest(&of_entries(vec![less.clone(), greater.clone()])).is_some());
    assert_eq!(write_manifest(&of_entries(vec![greater, less])), None);

    // Only the last field differs.
    let less = entry();
    let greater = Entry {
        orig: OriginId(digest(1 << 32)),
        ..less.clone()
    };
    assert!(write_manifest(&of_entries(vec![less.clone(), greater.clone()])).is_some());
    assert_eq!(write_manifest(&of_entries(vec![greater, less])), None);

    let less = anchor();
    let greater = Anchor {
        off: less.off + 1,
        ..less.clone()
    };
    assert!(write_manifest(&of_anchors(vec![less.clone(), greater.clone()])).is_some());
    assert_eq!(write_manifest(&of_anchors(vec![greater, less])), None);
}

#[test]
fn anchors_ascend_strictly() {
    let [a, b, c] = [1, 2, 256].map(|n| Anchor {
        aid: AnchorId(digest(n)),
        ..anchor()
    });
    let written = |l: &[&Anchor]| {
        let anchors = l.iter().map(|a| (*a).clone()).collect();
        write_manifest(&of_anchors(anchors)).is_some()
    };
    assert!(written(&[&a, &b, &c]));
    assert!(!written(&[&b, &a]));
    assert!(!written(&[&a, &a]));
    assert!(!written(&[&a, &c, &b]));
}

#[test]
fn a_manifest_of_another_scheme_is_not_written() {
    for schema in [0, 2, 256, u64::MAX] {
        let m = Manifest {
            schema,
            ..manifest()
        };
        assert_eq!(write_manifest(&m), None, "{schema}");
    }
}

#[test]
fn the_anchors_of_a_page_ascend_strictly() {
    let written = |pages| {
        let unit = unit_of(pages);
        let alone = write_unit(&unit).is_some();
        assert_eq!(write_signed_unit(&signed(unit, None)).is_some(), alone);
        alone
    };
    assert!(written(vec![verified(&[])]));
    assert!(written(vec![verified(&[45])]));
    assert!(written(vec![verified(&[45, 46, 256])]));
    assert!(!written(vec![verified(&[46, 45])]));
    assert!(!written(vec![verified(&[45, 45])]));
    // 256 is after 46, though its last byte is less.
    assert!(!written(vec![verified(&[45, 256, 46])]));
    // Every item is looked at.
    let (right, wrong) = (verified(&[45, 46]), verified(&[46, 45]));
    assert!(!written(vec![
        right.clone(),
        PageState::NoClaim,
        wrong.clone()
    ]));
    assert!(!written(vec![wrong, right]));
}

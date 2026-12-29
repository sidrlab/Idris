// SPDX-License-Identifier: MPL-2.0
//! Every value of `bytes.txt` is written as its bytes, and its bytes are read as it.

use std::collections::BTreeSet;

use idris_codec::*;
use idris_core::{AnchorId, EvId, OriginId, PolicyId};
use idris_evidence_core::{Anchor, Entry, Policy, ReleaseUnit, Skeleton, UnitRefusal};

use crate::reference;
use crate::values::*;

pub fn entries() -> Vec<(&'static str, Entry)> {
    vec![
        ("entry", entry()),
        ("entry-empty", entry_empty()),
        ("limit-entry", limit_entry()),
    ]
}

pub fn anchors() -> Vec<(&'static str, Anchor)> {
    vec![
        ("anchor", anchor()),
        ("anchor-verified", anchor_verified()),
        ("anchor-unavailable", anchor_unavailable()),
        ("limit-anchor", limit_anchor()),
    ]
}

pub fn policies() -> Vec<(&'static str, Policy)> {
    vec![
        ("policy", policy()),
        ("policy-empty", policy_empty()),
        ("policy-operations", policy_operations()),
        ("limit-policy", limit_policy()),
    ]
}

pub fn origins() -> Vec<(&'static str, Origin)> {
    use OriginKind::*;
    use OriginMethod::*;
    vec![
        ("origin-text_revision", origin(TextRevision, PackageImport)),
        (
            "origin-facsimile_revision",
            origin(FacsimileRevision, Acquisition { run: 5 }),
        ),
        ("origin-anchor", origin(Anchor, PackageImport)),
        ("origin-entry", origin(Entry, Acquisition { run: 4 })),
        ("limit-origin", limit_origin()),
    ]
}

pub fn skeletons() -> Vec<(&'static str, Skeleton)> {
    vec![
        ("skeleton", skeleton()),
        ("skeleton-empty", skeleton_empty()),
        ("limit-skeleton", limit_skeleton()),
    ]
}

fn units() -> Vec<(&'static str, ReleaseUnit)> {
    use UnitRefusal::*;
    vec![
        ("unit", unit()),
        ("unit-empty", unit_empty()),
        ("limit-unit", limit_unit()),
        ("unit-malformed_unit", ReleaseUnit::Withheld(MalformedUnit)),
        (
            "unit-invalid_snapshot",
            ReleaseUnit::Withheld(InvalidSnapshot),
        ),
        ("unit-invalid_policy", ReleaseUnit::Withheld(InvalidPolicy)),
        ("unit-stale_policy", ReleaseUnit::Withheld(StalePolicy)),
        ("unit-invalid_unit", ReleaseUnit::Withheld(InvalidUnit)),
    ]
}

#[test]
fn every_object_is_written_as_its_reference_bytes() {
    let mut written: Vec<(&str, Object)> = vec![
        ("manifest", write_manifest(&manifest()).unwrap()),
        ("manifest-empty", write_manifest(&manifest_empty()).unwrap()),
        ("limit-manifest", write_manifest(&limit_manifest()).unwrap()),
        (
            "skeleton-object",
            skeleton_object(&reference()["skeleton"].bytes),
        ),
        ("skeleton-object-any", skeleton_object(&[1, 200])),
    ];
    written.extend(entries().iter().map(|(name, v)| (*name, write_entry(v))));
    written.extend(anchors().iter().map(|(name, v)| (*name, write_anchor(v))));
    written.extend(policies().iter().map(|(name, v)| (*name, write_policy(v))));
    written.extend(origins().iter().map(|(name, v)| (*name, write_origin(v))));
    written.extend(
        units()
            .iter()
            .map(|(name, v)| (*name, write_unit(v).unwrap())),
    );

    let lines = reference();
    for (name, object) in &written {
        assert_eq!(object.bytes, lines[name].bytes, "{name}");
        assert_eq!(Some(object.address), lines[name].address, "{name}");
    }
    // No object of the file is left out; those of a content have only an address here.
    let mut names: BTreeSet<&str> = written.iter().map(|(name, _)| *name).collect();
    names.extend(["content", "content-empty"]);
    let objects = lines.iter().filter(|(_, line)| line.address.is_some());
    assert_eq!(names, objects.map(|(name, _)| *name).collect());
}

#[test]
fn a_content_has_the_reference_address() {
    let lines = reference();
    assert_eq!(Some(content_address(&[1, 200])), lines["content"].address);
    assert_eq!(Some(content_address(&[])), lines["content-empty"].address);
}

#[test]
fn every_object_is_read_as_its_value_with_its_address() {
    let lines = reference();
    let address = |name: &str| lines[name].address.unwrap();
    for (name, v) in entries() {
        let id = EvId(address(name));
        let read = read_entry(&lines[name].bytes);
        assert_eq!(read, Some(Entry { id, ..v }), "{name}");
    }
    for (name, v) in anchors() {
        let aid = AnchorId(address(name));
        let read = read_anchor(&lines[name].bytes);
        assert_eq!(read, Some(Anchor { aid, ..v }), "{name}");
    }
    for (name, v) in policies() {
        let pid = PolicyId(address(name));
        let read = read_policy(&lines[name].bytes);
        assert_eq!(read, Some(Policy { pid, ..v }), "{name}");
    }
    for (name, v) in origins() {
        let read = read_origin(&lines[name].bytes);
        assert_eq!(read, Some((v, OriginId(address(name)))), "{name}");
    }
    for (name, sb) in [
        ("skeleton-object", &lines["skeleton"].bytes[..]),
        ("skeleton-object-any", &[1, 200]),
    ] {
        let read = read_skeleton_object(&lines[name].bytes);
        assert_eq!(read, Some((sb, address(name))), "{name}");
    }
}

#[test]
fn every_skeleton_is_written_and_read_as_its_reference_bytes() {
    let lines = reference();
    for (name, sk) in skeletons() {
        let sb = &lines[name].bytes;
        assert_eq!(write_skeleton(&sk).as_ref(), Some(sb), "{name}");
        assert_eq!(read_skeleton(sb), SkeletonRead::Decoded(sk), "{name}");
    }
    let sb = &lines["skeleton-translation"].bytes;
    assert_eq!(read_skeleton(sb), SkeletonRead::Translation);
}

/// The address field of the value written is not read: with any other in its place
/// the object is the same.
#[test]
fn the_address_field_is_not_a_part_of_the_object() {
    let other = crate::digest(77);
    let e = Entry {
        id: EvId(other),
        ..entry()
    };
    assert_eq!(write_entry(&e), write_entry(&entry()));
    let a = Anchor {
        aid: AnchorId(other),
        ..anchor()
    };
    assert_eq!(write_anchor(&a), write_anchor(&anchor()));
    let pi = Policy {
        pid: PolicyId(other),
        ..policy()
    };
    assert_eq!(write_policy(&pi), write_policy(&policy()));
}

/// The labels of CODEC.md, taken or set aside, and the two that docs/specs/codec.md
/// adds: two values of different types never have the same bytes (law C4).
#[test]
fn all_labels_differ() {
    let codec = include_str!("../../../../research/evidence-agent/CODEC.md");
    let (_, tables) = codec.split_once("## Метки и адреса").unwrap();
    let (tables, _) = tables.split_once("## Законы кодека").unwrap();
    let rows = tables.lines().filter(|line| line.starts_with("| `idris:"));
    let labels: Vec<&str> = rows
        .flat_map(|line| line.split('|').nth(1).unwrap().split('`'))
        .filter(|part| part.starts_with("idris:"))
        .collect();
    assert_eq!(labels.len(), 21);
    let new = ["idris:e0:origin", "idris:e0:content"];
    let all: BTreeSet<&str> = labels.iter().copied().chain(new).collect();
    assert_eq!(all.len(), 23);
}

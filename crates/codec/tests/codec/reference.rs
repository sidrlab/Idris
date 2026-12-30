// SPDX-License-Identifier: MPL-2.0
//! Every value of `bytes.txt` is written as its bytes, and its bytes are read as it.

use std::collections::BTreeSet;

use idris_codec::*;
use idris_core::{AnchorId, EvId, ObjId, OriginId, PolicyId, RevId};
use idris_evidence_core::{Anchor, Entry, Policy, ReleaseUnit, Skeleton, UnitRefusal};

use crate::values::*;
use crate::{digest, reference};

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
    use OriginMethod::PackageImport;
    vec![
        ("origin-text_revision", origin(TextRevision, PackageImport)),
        (
            "origin-facsimile_revision",
            origin(FacsimileRevision, acquisition(5)),
        ),
        ("origin-anchor", origin(Anchor, PackageImport)),
        ("origin-entry", origin(Entry, acquisition(4))),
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

    written.extend([
        ("request", write_request(&request())),
        ("request-no-page", write_request(&request_no_page())),
        ("limit-request", write_request(&limit_request())),
    ]);
    written.extend(
        [
            ("signed-unit", signed_unit()),
            ("signed-unit-withheld", signed_unit_withheld()),
            ("limit-signed-unit", limit_signed_unit()),
        ]
        .map(|(name, v)| (name, write_signed_unit(&v).unwrap())),
    );

    let lines = reference();
    for (name, object) in &written {
        assert_eq!(object.bytes, lines[name].bytes, "{name}");
        assert_eq!(Some(object.address), lines[name].address, "{name}");
    }
    // No object of the file is left out; the crate gives only the address of these, and
    // the three tests below compare it.
    let mut names: BTreeSet<&str> = written.iter().map(|(name, _)| *name).collect();
    names.extend(["content", "content-empty", "release-key"]);
    names.extend(["text-revision", "limit-text-revision"]);
    names.extend(["tpayload-empty", "input-O-empty", "input-H-empty"]);
    names.extend(["input-Rv-none", "input-X-empty"]);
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
fn a_text_revision_has_the_reference_address() {
    let lines = reference();
    let address = |name: &str| RevId(lines[name].address.unwrap());
    let of = |obj, text: Vec<char>| text_revision_address(ObjId(obj), &String::from_iter(text));
    assert_eq!(of(digest(2), entry().txt), address("text-revision"));
    assert_eq!(of(d(0x10), edges()), address("limit-text-revision"));
}

#[test]
fn a_release_key_and_the_absent_inputs_have_the_reference_addresses() {
    let lines = reference();
    let address = |name: &str| lines[name].address.unwrap();
    let key = std::array::from_fn(|i| 16 + i as u8);
    assert_eq!(release_key_id(&key), address("release-key"));
    let expected = Inputs {
        dpay: address("tpayload-empty"),
        d_o: address("input-O-empty"),
        d_h: address("input-H-empty"),
        d_rv: address("input-Rv-none"),
        d_x: address("input-X-empty"),
    };
    assert_eq!(Inputs::none(), expected);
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
    let other = digest(77);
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

/// The labels of CODEC.md, taken or set aside, and those that docs/specs/codec.md and
/// docs/specs/signer.md add: two values of different types never have the same bytes
/// (law C4).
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
    let new = [
        "idris:e0:origin",
        "idris:e0:content",
        "idris:e0:text-revision",
        "idris:e0:release-key",
    ];
    let all: BTreeSet<&str> = labels.iter().copied().chain(new).collect();
    assert_eq!(all.len(), 25);
}

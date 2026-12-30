// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «Provenance объектов»: what the core observed (source, method,
//! build, moment); records are immutable and the same one again adds none.

mod common;

use common::TempDir;
use idris_core::{Digest, Time};
use idris_storage::{Error, Method, ObjectKind, Provenance, Store};

const TEXT_REVISION: Provenance = Provenance {
    obj: Digest([1; 32]),
    kind: ObjectKind::TextRevision,
    method: Method::PackageImport,
    source: Digest([2; 32]),
};

fn record(store: &mut Store, t: u64, p: &Provenance) -> Result<(), Error> {
    let mut tr = store.begin(|| Time(t))?;
    tr.record_provenance(p)?;
    tr.commit()
}

#[test]
fn observed_provenance_is_kept() {
    let dir = TempDir::new("prov-keep");
    let mut store = Store::open(&dir.db()).unwrap();
    record(&mut store, 100, &TEXT_REVISION).unwrap();
    let got = store.provenance(Digest([1; 32])).unwrap();
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].provenance, TEXT_REVISION);
    assert_eq!(got[0].t, Time(100));
    assert_eq!(got[0].core_version, env!("CARGO_PKG_VERSION"));
}

#[test]
fn same_provenance_again_adds_no_record() {
    let dir = TempDir::new("prov-repeat");
    let mut store = Store::open(&dir.db()).unwrap();
    record(&mut store, 100, &TEXT_REVISION).unwrap();
    record(&mut store, 200, &TEXT_REVISION).unwrap();
    let got = store.provenance(Digest([1; 32])).unwrap();
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].t, Time(100));
}

#[test]
fn another_kind_of_the_same_object_from_the_same_source_is_a_conflict() {
    let dir = TempDir::new("prov-conflict");
    let mut store = Store::open(&dir.db()).unwrap();
    record(&mut store, 100, &TEXT_REVISION).unwrap();
    let facsimile = Provenance {
        kind: ObjectKind::FacsimileRevision,
        ..TEXT_REVISION
    };
    assert!(matches!(
        record(&mut store, 200, &facsimile),
        Err(Error::ProvenanceConflict)
    ));
    assert_eq!(store.provenance(Digest([1; 32])).unwrap().len(), 1);
}

#[test]
fn another_source_is_another_record() {
    let dir = TempDir::new("prov-sources");
    let mut store = Store::open(&dir.db()).unwrap();
    let first = TEXT_REVISION;
    let second = Provenance {
        source: Digest([3; 32]),
        method: Method::Acquisition,
        ..first
    };
    record(&mut store, 100, &first).unwrap();
    record(&mut store, 100, &second).unwrap();
    let got = store.provenance(Digest([1; 32])).unwrap();
    assert_eq!(
        got.iter().map(|r| r.provenance).collect::<Vec<_>>(),
        vec![first, second]
    );
}

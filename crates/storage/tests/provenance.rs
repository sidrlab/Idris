// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «Provenance объектов»: what the core observed (source, method,
//! build, moment) beside the declared provenance kept as bytes; records are
//! immutable and a repeated import adds none.

mod common;

use common::TempDir;
use idris_core::{Digest, Time};
use idris_storage::{Error, Method, ObjectKind, Provenance, Store};

fn text_revision(declared: &[u8]) -> Provenance {
    Provenance {
        obj: Digest([1; 32]),
        kind: ObjectKind::TextRevision,
        method: Method::PackageImport,
        source: Digest([2; 32]),
        declared: Some(declared.to_vec()),
    }
}

fn record(store: &mut Store, t: u64, p: &Provenance) -> Result<(), Error> {
    let mut tr = store.begin(|| Time(t))?;
    tr.record_provenance(p)?;
    tr.commit()
}

#[test]
fn observed_and_declared_provenance_is_kept() {
    let dir = TempDir::new("prov-keep");
    let mut store = Store::open(&dir.db()).unwrap();
    let p = text_revision(b"declared: OCR Kraken, checked by a human");
    record(&mut store, 100, &p).unwrap();
    let got = store.provenance(Digest([1; 32])).unwrap();
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].provenance, p);
    assert_eq!(got[0].t, Time(100));
    assert_eq!(got[0].core_version, env!("CARGO_PKG_VERSION"));
}

#[test]
fn repeated_import_adds_no_record() {
    let dir = TempDir::new("prov-repeat");
    let mut store = Store::open(&dir.db()).unwrap();
    let p = text_revision(b"declared");
    record(&mut store, 100, &p).unwrap();
    record(&mut store, 200, &p).unwrap();
    let got = store.provenance(Digest([1; 32])).unwrap();
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].t, Time(100));
}

#[test]
fn other_declared_bytes_from_the_same_source_are_a_conflict() {
    let dir = TempDir::new("prov-conflict");
    let mut store = Store::open(&dir.db()).unwrap();
    record(&mut store, 100, &text_revision(b"declared")).unwrap();
    assert!(matches!(
        record(&mut store, 200, &text_revision(b"declared otherwise")),
        Err(Error::ProvenanceConflict)
    ));
    assert_eq!(store.provenance(Digest([1; 32])).unwrap().len(), 1);
}

#[test]
fn another_source_is_another_record() {
    let dir = TempDir::new("prov-sources");
    let mut store = Store::open(&dir.db()).unwrap();
    let first = text_revision(b"declared");
    let mut second = first.clone();
    second.source = Digest([3; 32]);
    second.method = Method::Acquisition;
    second.declared = None;
    record(&mut store, 100, &first).unwrap();
    record(&mut store, 100, &second).unwrap();
    let got = store.provenance(Digest([1; 32])).unwrap();
    assert_eq!(
        got.iter().map(|r| r.provenance.clone()).collect::<Vec<_>>(),
        vec![first, second]
    );
}

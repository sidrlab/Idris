// SPDX-License-Identifier: MPL-2.0
//! docs/specs/signer.md «Выпуск»: what a release is computed from, and what is compared
//! with it at the signature.

mod common;

use common::{
    CTX, DELTA, EPS, FOREVER, TempDir, anchor, ev, package, pid, policy, rev, storage_policy,
};
use idris_codec::{Object, read_policy, write_policy};
use idris_core::Time;
use idris_storage::{Error, ReleaseKeyRecord, Store};

fn publish(store: &mut Store, t: u64, rev: &Object) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    tr.publish_policy(rev, EPS).unwrap();
    tr.commit().unwrap();
}

fn add_key(store: &mut Store, t: u64, public: [u8; 32]) -> ReleaseKeyRecord {
    let mut tr = store.begin(|| Time(t)).unwrap();
    let key_id = tr.add_release_key(&public).unwrap();
    tr.commit().unwrap();
    ReleaseKeyRecord { key_id, public }
}

#[test]
fn snapshot_of_a_new_database_has_only_its_moment() {
    let dir = TempDir::new("snapshot-new");
    let mut store = Store::open(&dir.db()).unwrap();
    let snapshot = store.snapshot(|| Time(5), rev(1)).unwrap();
    assert_eq!(snapshot.t, Time(5));
    assert_eq!(snapshot.policy, None);
    assert_eq!(snapshot.key, None);
    assert_eq!(snapshot.anchors, []);
}

#[test]
fn snapshot_has_the_anchors_of_the_revision_asked_for() {
    let books = [
        package("a", b"pdf", "one text", &[(0, 3), (3, 8)]),
        package("b", b"pdf", "two text", &[(0, 8)]),
    ];
    let texts = [&books[0], &books[1]].map(|book| (book.rev(), FOREVER));
    let dir = TempDir::new("snapshot-anchors");
    let mut store = Store::open(&dir.db()).unwrap();
    let storage = write_policy(&storage_policy(100, DELTA, &texts, &[]));
    publish(&mut store, 100, &storage);
    for book in &books {
        store.import_package(|| Time(100), &CTX, book).unwrap();
    }
    for book in &books {
        let mut expected = book.anchors().to_vec();
        expected.sort_by_key(|a| a.aid);
        let snapshot = store.snapshot(|| Time(100), book.rev()).unwrap();
        assert_eq!(snapshot.anchors, expected);
    }
}

#[test]
fn snapshot_has_the_current_policy_and_the_current_key() {
    let dir = TempDir::new("snapshot-current");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(100, &[], &[]));
    add_key(&mut store, 100, [1; 32]);
    let current = policy(200, &[(ev(1), 150)], &[(anchor(2), 160)]);
    publish(&mut store, 200, &current);
    let key = add_key(&mut store, 200, [2; 32]);

    let snapshot = store.snapshot(|| Time(300), rev(1)).unwrap();
    assert_eq!(snapshot.policy, read_policy(&current.bytes));
    assert_eq!(snapshot.policy.unwrap().pid, pid(&current));
    assert_eq!(snapshot.key, Some(key));
}

#[test]
fn snapshot_before_the_watermark_is_refused_and_moves_nothing() {
    let dir = TempDir::new("snapshot-clock");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(100, &[], &[]));
    let behind = store.snapshot(|| Time(99), rev(1));
    assert!(matches!(behind, Err(Error::ClockBehindWatermark)));
    assert_eq!(store.snapshot(|| Time(100), rev(1)).unwrap().t, Time(100));
    assert_eq!(store.snapshot(|| Time(500), rev(1)).unwrap().t, Time(500));
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
}

#[test]
fn transition_reads_what_is_current_in_it() {
    let dir = TempDir::new("snapshot-transition");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(100)).unwrap();
    assert_eq!(tr.current_policy().unwrap(), None);
    assert_eq!(tr.current_release_key().unwrap(), None);
    let rev = policy(100, &[], &[]);
    tr.publish_policy(&rev, EPS).unwrap();
    let key_id = tr.add_release_key(&[1; 32]).unwrap();
    let public = [1; 32];
    assert_eq!(tr.current_policy().unwrap().unwrap().pid, pid(&rev));
    assert_eq!(
        tr.current_release_key().unwrap(),
        Some(ReleaseKeyRecord { key_id, public })
    );
    drop(tr);
    assert_eq!(store.current_policy().unwrap(), None);
    assert_eq!(store.current_release_key().unwrap(), None);
}

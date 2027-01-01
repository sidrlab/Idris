// SPDX-License-Identifier: MPL-2.0
//! docs/specs/signer.md «Хранилище»: the release keys, the last of which is the
//! current one, and the record of a release in AuditLog.

mod common;

use common::{CTX, EPS, TempDir, pid, policy};
use idris_core::{Context, Digest, PolicyId, SubjId, Time};
use idris_evidence_core::UnitRefusal;
use idris_storage::{AuditEvent, AuditRecord, Error, Release, ReleaseKeyRecord, Store};

/// The public keys of the vectors 1 and 2 of RFC 8032 §7.1 and the first 8 bytes of
/// their key_id, from docs/specs/signer-examples.md.
const KEY_1: ([u8; 32], u64) = (
    [
        0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07,
        0x3a, 0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07,
        0x51, 0x1a,
    ],
    0x4c01_9358_128d_8476,
);
const KEY_2: ([u8; 32], u64) = (
    [
        0x3d, 0x40, 0x17, 0xc3, 0xe8, 0x43, 0x89, 0x5a, 0x92, 0xb7, 0x0a, 0xa7, 0x4d, 0x1b, 0x7e,
        0xbc, 0x9c, 0x98, 0x2c, 0xcf, 0x2e, 0xc4, 0x96, 0x8c, 0xc0, 0xcd, 0x55, 0xf1, 0x2a, 0xf4,
        0x66, 0x0c,
    ],
    0x29e5_4d9b_4550_e3d6,
);

fn add_key(store: &mut Store, t: u64, public: &[u8; 32]) -> Result<Digest, Error> {
    let mut tr = store.begin(|| Time(t))?;
    let key_id = tr.add_release_key(public)?;
    tr.commit()?;
    Ok(key_id)
}

#[test]
fn new_database_has_no_release_key() {
    let dir = TempDir::new("key-none");
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.current_release_key().unwrap(), None);
}

#[test]
fn last_added_release_key_is_the_current_one() {
    let dir = TempDir::new("key-last");
    let mut store = Store::open(&dir.db()).unwrap();
    for (t, (public, prefix)) in [(100, KEY_1), (200, KEY_2)] {
        let key_id = add_key(&mut store, t, &public).unwrap();
        assert_eq!(key_id.0[..8], prefix.to_be_bytes());
        drop(store);
        store = Store::open(&dir.db()).unwrap();
        assert_eq!(
            store.current_release_key().unwrap(),
            Some(ReleaseKeyRecord { key_id, public })
        );
        assert_eq!(store.watermark().unwrap(), Some(Time(t)));
    }
}

#[test]
fn context_of_the_user_has_the_subject_of_the_current_key() {
    let dir = TempDir::new("user-context");
    let mut store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.context().unwrap(), CTX);
    for n in [1, 2] {
        let Digest(key_id) = add_key(&mut store, 100, &[n; 32]).unwrap();
        let subj = u64::from_be_bytes(key_id[..8].try_into().unwrap());
        let subj = SubjId(subj);
        assert_eq!(store.context().unwrap(), Context { subj, ..CTX });
    }
}

#[test]
fn release_key_is_added_only_once() {
    let dir = TempDir::new("key-once");
    let mut store = Store::open(&dir.db()).unwrap();
    add_key(&mut store, 100, &KEY_1.0).unwrap();
    let current = add_key(&mut store, 100, &KEY_2.0).unwrap();
    assert!(matches!(
        add_key(&mut store, 200, &KEY_1.0),
        Err(Error::Refused("append-only record"))
    ));
    assert_eq!(
        store.current_release_key().unwrap().unwrap().key_id,
        current
    );
}

/// Π with iss 100 is Cur, and both keys are added at t = 100: the previous one and
/// the current one.
fn ready(dir: &TempDir) -> (Store, PolicyId, [Digest; 2]) {
    let mut store = Store::open(&dir.db()).unwrap();
    let p1 = policy(100, &[], &[]);
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&p1, EPS).unwrap();
    tr.commit().unwrap();
    let keys = [KEY_1, KEY_2].map(|(public, _)| add_key(&mut store, 100, &public).unwrap());
    (store, pid(&p1), keys)
}

#[test]
fn release_is_recorded_with_the_reason_of_a_withheld_unit() {
    let dir = TempDir::new("release-keep");
    let (mut store, ppid, [_, key_id]) = ready(&dir);
    let releases = [
        None,
        Some(UnitRefusal::MalformedUnit),
        Some(UnitRefusal::InvalidSnapshot),
        Some(UnitRefusal::InvalidPolicy),
        Some(UnitRefusal::StalePolicy),
        Some(UnitRefusal::InvalidUnit),
    ]
    .map(|reason| Release {
        ppid,
        rqid: Digest([7; 32]),
        key_id,
        reason,
    });
    let mut tr = store.begin(|| Time(150)).unwrap();
    for r in &releases {
        tr.record_release(r).unwrap();
    }
    tr.commit().unwrap();
    let expected: Vec<AuditRecord> = (2..)
        .zip(releases)
        .map(|(seq, r)| AuditRecord {
            seq,
            t: Time(150),
            event: AuditEvent::Release(r),
        })
        .collect();
    assert_eq!(store.audit_records().unwrap()[1..], expected);
}

#[test]
fn release_under_another_policy_or_key_is_refused() {
    let dir = TempDir::new("release-current");
    let (mut store, ppid, [previous, key_id]) = ready(&dir);
    let release = |ppid, key_id| Release {
        ppid,
        rqid: Digest([7; 32]),
        key_id,
        reason: None,
    };
    let mut tr = store.begin(|| Time(150)).unwrap();
    let stray = PolicyId(Digest([9; 32]));
    assert!(matches!(
        tr.record_release(&release(stray, key_id)),
        Err(Error::PolicyMismatch)
    ));
    assert!(matches!(tr.commit(), Err(Error::Poisoned)));
    let mut tr = store.begin(|| Time(150)).unwrap();
    assert!(matches!(
        tr.record_release(&release(ppid, previous)),
        Err(Error::ReleaseKeyMismatch)
    ));
    assert!(matches!(tr.commit(), Err(Error::Poisoned)));
    assert_eq!(store.audit_records().unwrap().len(), 1);
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
}

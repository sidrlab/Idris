// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «Публикация Π»: the S2 address, iss newer than Cur, monotone
//! revocations S9. A refused publication leaves Cur, W and PolicyStore as
//! they were.

mod common;

use common::{EPS, SCHEMA, TempDir, anchor, ev, obj_prefix, policy, sha256};
use idris_core::{PolicyId, Time};
use idris_storage::{Error, PolicyHead, PolicyRevision, Store};

fn publish(store: &mut Store, t: u64, rev: &PolicyRevision) -> Result<(), Error> {
    let mut tr = store.begin(|| Time(t))?;
    tr.publish_policy(rev, EPS)?;
    tr.commit()
}

fn head(rev: &PolicyRevision) -> PolicyHead {
    PolicyHead {
        pid: rev.pid,
        iss: rev.iss,
        delta: rev.delta,
    }
}

#[test]
fn first_publication_sets_cur() {
    let dir = TempDir::new("pol-first");
    let mut store = Store::open(&dir.db()).unwrap();
    let p1 = policy(100, &[(ev(1), 20)], &[]);
    publish(&mut store, 100, &p1).unwrap();
    assert_eq!(store.current_policy().unwrap(), Some(head(&p1)));
    drop(store);
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.current_policy().unwrap(), Some(head(&p1)));
}

#[test]
fn address_must_be_the_sha256_of_the_bytes() {
    let dir = TempDir::new("pol-addr");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut bad = policy(100, &[], &[]);
    bad.pid = PolicyId(sha256(b"something else"));
    assert!(matches!(
        publish(&mut store, 100, &bad),
        Err(Error::AddressMismatch)
    ));
    assert_eq!(store.current_policy().unwrap(), None);
    assert_eq!(store.watermark().unwrap(), None);
}

#[test]
fn bytes_must_carry_the_policy_tag_and_schema() {
    let dir = TempDir::new("pol-tag");
    let mut store = Store::open(&dir.db()).unwrap();
    for prefix in [
        obj_prefix("idris:e0:entry", SCHEMA),
        obj_prefix("idris:e0:policy", SCHEMA + 1),
        b"idris:e0:policy".to_vec(),
    ] {
        let mut rev = policy(100, &[], &[]);
        rev.body = prefix;
        rev.body.extend_from_slice(b"rules");
        rev.pid = PolicyId(sha256(&rev.body));
        assert!(matches!(
            publish(&mut store, 100, &rev),
            Err(Error::AddressMismatch)
        ));
    }
    assert_eq!(store.current_policy().unwrap(), None);
}

#[test]
fn revision_not_newer_than_cur_is_refused() {
    let dir = TempDir::new("pol-iss");
    let mut store = Store::open(&dir.db()).unwrap();
    let p1 = policy(100, &[], &[]);
    publish(&mut store, 100, &p1).unwrap();
    for iss in [100, 99] {
        let old = policy(iss, &[(ev(9), 1)], &[]);
        assert!(matches!(
            publish(&mut store, 200, &old),
            Err(Error::PolicyNotNewer)
        ));
    }
    assert_eq!(store.current_policy().unwrap(), Some(head(&p1)));
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
}

#[test]
fn dropping_a_revocation_of_cur_is_refused() {
    let dir = TempDir::new("pol-s9-drop");
    let mut store = Store::open(&dir.db()).unwrap();
    let p1 = policy(100, &[(ev(1), 20)], &[(anchor(2), 30)]);
    publish(&mut store, 100, &p1).unwrap();
    for p2 in [
        policy(200, &[], &[(anchor(2), 30)]),
        policy(200, &[(ev(1), 20)], &[]),
        // The same id in the other list does not keep it.
        policy(200, &[(ev(1), 20), (ev(2), 30)], &[(anchor(1), 20)]),
    ] {
        assert!(matches!(
            publish(&mut store, 200, &p2),
            Err(Error::RevocationsNotMonotone)
        ));
    }
    assert_eq!(store.current_policy().unwrap(), Some(head(&p1)));
}

#[test]
fn moving_a_revocation_later_is_refused() {
    let dir = TempDir::new("pol-s9-later");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(
        &mut store,
        100,
        &policy(100, &[(ev(1), 20)], &[(anchor(2), 30)]),
    )
    .unwrap();
    for p2 in [
        policy(200, &[(ev(1), 21)], &[(anchor(2), 30)]),
        policy(200, &[(ev(1), 20)], &[(anchor(2), 31)]),
    ] {
        assert!(matches!(
            publish(&mut store, 200, &p2),
            Err(Error::RevocationsNotMonotone)
        ));
    }
}

#[test]
fn keeping_or_moving_a_revocation_earlier_is_accepted() {
    let dir = TempDir::new("pol-s9-ok");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(
        &mut store,
        100,
        &policy(100, &[(ev(1), 20)], &[(anchor(2), 30)]),
    )
    .unwrap();
    let p2 = policy(200, &[(ev(1), 20), (ev(3), 50)], &[(anchor(2), 30)]);
    publish(&mut store, 200, &p2).unwrap();
    let p3 = policy(300, &[(ev(1), 15), (ev(3), 50)], &[(anchor(2), 10)]);
    publish(&mut store, 300, &p3).unwrap();
    assert_eq!(store.current_policy().unwrap(), Some(head(&p3)));
    // p3 dropped nothing, but a fourth revision must keep ev(3) too.
    let p4 = policy(400, &[(ev(1), 15)], &[(anchor(2), 10)]);
    assert!(matches!(
        publish(&mut store, 400, &p4),
        Err(Error::RevocationsNotMonotone)
    ));
}

#[test]
fn transition_that_hit_an_error_cannot_be_committed() {
    let dir = TempDir::new("pol-poison");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(100, &[(ev(1), 20)], &[])).unwrap();
    let mut tr = store.begin(|| Time(200)).unwrap();
    assert!(tr.publish_policy(&policy(200, &[], &[]), EPS).is_err());
    assert!(matches!(tr.commit(), Err(Error::Poisoned)));
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
}

#[test]
fn revision_from_the_future_is_refused_with_the_moment_of_the_transition() {
    let dir = TempDir::new("pol-future");
    let mut store = Store::open(&dir.db()).unwrap();
    // ε = 10: iss = t + ε is accepted, iss = t + ε + 1 is not.
    let mut tr = store.begin(|| Time(100)).unwrap();
    assert!(matches!(
        tr.publish_policy(&policy(111, &[], &[]), 10),
        Err(Error::PolicyFromFuture)
    ));
    drop(tr);
    assert_eq!(store.current_policy().unwrap(), None);
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&policy(110, &[], &[]), 10).unwrap();
    tr.commit().unwrap();
    assert_eq!(store.current_policy().unwrap().unwrap().iss, Time(110));
}

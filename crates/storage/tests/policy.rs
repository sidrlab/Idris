// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «Публикация Π»: the S2 address, iss newer than Cur, monotone
//! revocations S9. A refused publication leaves Cur, W and PolicyStore as
//! they were.

mod common;

use common::{
    DELTA, EPS, TempDir, anchor, ev, pid, policy, policy_with_delta, rev, rule, with_rules,
};
use idris_codec::{Object, skeleton_object, write_policy};
use idris_core::{BasisId, Digest, Op, Time};
use idris_evidence_core::{Effect, Policy};
use idris_storage::{Error, PolicyHead, Store};
use sha2::{Digest as _, Sha256};

fn publish(store: &mut Store, t: u64, rev: &Object) -> Result<(), Error> {
    let mut tr = store.begin(|| Time(t))?;
    tr.publish_policy(rev, EPS)?;
    tr.commit()
}

fn head(iss: u64, rev: &Object) -> PolicyHead {
    PolicyHead {
        pid: pid(rev),
        iss: Time(iss),
        delta: DELTA,
    }
}

#[test]
fn first_publication_sets_cur() {
    let dir = TempDir::new("pol-first");
    let mut store = Store::open(&dir.db()).unwrap();
    let p1 = policy(100, &[(ev(1), 20)], &[]);
    publish(&mut store, 100, &p1).unwrap();
    assert_eq!(store.current_policy().unwrap(), Some(head(100, &p1)));
    drop(store);
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.current_policy().unwrap(), Some(head(100, &p1)));
}

#[test]
fn address_must_be_the_sha256_of_the_bytes() {
    let dir = TempDir::new("pol-addr");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut bad = policy(100, &[], &[]);
    bad.address = Digest([1; 32]);
    assert!(matches!(
        publish(&mut store, 100, &bad),
        Err(Error::AddressMismatch)
    ));
    assert_eq!(store.current_policy().unwrap(), None);
    assert_eq!(store.watermark().unwrap(), None);
}

#[test]
fn bytes_must_be_the_object_of_a_policy() {
    let dir = TempDir::new("pol-bytes");
    let mut store = Store::open(&dir.db()).unwrap();
    let good = policy(100, &[(ev(1), 20)], &[]).bytes;
    let mut other_scheme = good.clone();
    // The length of the label, the label, the number of the scheme.
    let last = 8 + "idris:e0:policy".len() + 7;
    assert_eq!(other_scheme[last], 1);
    other_scheme[last] = 2;
    for bytes in [
        // The bytes of a policy, but under the label of a skeleton.
        skeleton_object(&good).bytes,
        other_scheme,
        good[..good.len() - 1].to_vec(),
        [&good[..], &[0]].concat(),
        vec![],
    ] {
        let address = Digest(Sha256::digest(&bytes).into());
        assert!(matches!(
            publish(&mut store, 100, &Object { bytes, address }),
            Err(Error::NotAPolicy)
        ));
    }
    assert_eq!(store.current_policy().unwrap(), None);
    assert_eq!(store.watermark().unwrap(), None);
}

/// The end of Fresh, iss + Δ, is a moment too, and the schema adds it up.
#[test]
fn moments_from_2_to_the_63_are_refused() {
    const LAST: u64 = i64::MAX as u64;
    // The lists that the store keeps in the bytes alone.
    let kept_in_bytes = |rvb: u64, rvo: u64| {
        write_policy(&Policy {
            rvb: vec![(BasisId(1), Time(100)), (BasisId(2), Time(rvb))],
            rvo: vec![(rev(1), Time(100)), (rev(2), Time(rvo))],
            ..with_rules(100, 1, vec![])
        })
    };
    let dir = TempDir::new("pol-range");
    let mut store = Store::open(&dir.db()).unwrap();
    for bad in [
        policy_with_delta(100, LAST - 99, &[], &[]),
        policy_with_delta(100, LAST + 1, &[], &[]),
        policy_with_delta(100, u64::MAX, &[], &[]),
        policy_with_delta(100, u64::MAX - 100, &[], &[]),
        policy_with_delta(LAST + 1, 1, &[], &[]),
        policy(100, &[(ev(1), LAST + 1)], &[]),
        policy(100, &[], &[(anchor(1), LAST + 1)]),
        kept_in_bytes(LAST + 1, LAST),
        kept_in_bytes(LAST, LAST + 1),
    ] {
        let mut tr = store.begin(|| Time(100)).unwrap();
        assert!(matches!(
            tr.publish_policy(&bad, u64::MAX),
            Err(Error::OutOfRange)
        ));
        drop(tr);
        assert_eq!(store.current_policy().unwrap(), None);
    }
    let last = policy_with_delta(100, LAST - 100, &[(ev(1), LAST)], &[(anchor(1), LAST)]);
    publish(&mut store, 100, &last).unwrap();
    assert_eq!(
        store.current_policy().unwrap(),
        Some(PolicyHead {
            pid: pid(&last),
            iss: Time(100),
            delta: LAST - 100,
        })
    );
    let dir = TempDir::new("pol-range-bytes");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &kept_in_bytes(LAST, LAST)).unwrap();
}

/// WF_Π, G3 of the gate: Δ ≥ 1, the numbers of the rules differ, no rule has an empty term.
#[test]
fn revision_that_the_gate_calls_invalid_is_refused() {
    let dir = TempDir::new("pol-wf");
    let mut store = Store::open(&dir.db()).unwrap();
    let storage = |rid, until| rule(rid, Effect::Allow, Op::Storage, rev(7), until);
    for bad in [
        with_rules(100, 0, vec![]),
        with_rules(100, DELTA, vec![storage(1, 500), storage(1, 600)]),
        with_rules(100, DELTA, vec![storage(1, 0)]),
    ] {
        assert!(matches!(
            publish(&mut store, 100, &write_policy(&bad)),
            Err(Error::InvalidPolicy)
        ));
        assert_eq!(store.current_policy().unwrap(), None);
    }
    // One that is not fresh yet is valid all the same.
    let good = with_rules(200, DELTA, vec![storage(1, 500), storage(2, 1)]);
    publish(&mut store, 100, &write_policy(&good)).unwrap();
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
    assert_eq!(store.current_policy().unwrap(), Some(head(100, &p1)));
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
    assert_eq!(store.current_policy().unwrap(), Some(head(100, &p1)));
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
    assert_eq!(store.current_policy().unwrap(), Some(head(300, &p3)));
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

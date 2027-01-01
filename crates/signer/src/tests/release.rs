// SPDX-License-Identifier: MPL-2.0
//! `prepare` and `sign` (docs/specs/signer.md, «Выпуск»). On the device the policy ends the
//! term of the quote at 2000, the key 0 is current, and the request 7 is stored.

use idris_codec::write_skeleton;
use idris_core::*;
use idris_evidence_core::*;
use idris_storage::{Error, Release};

use super::device::{Device, Fault};
use super::{digest, next_policy, policy, refused, seed, translation};
use crate::Refusal;

/// Nothing was signed: AuditLog has no release, and the watermark stands where it was.
#[track_caller]
fn assert_nothing_signed(device: &Device, watermark: u64) {
    assert_eq!(device.releases(), []);
    assert_eq!(device.watermark(), Some(Time(watermark)));
}

#[test]
fn a_release_is_signed_and_recorded() {
    let device = Device::ready();
    let ppid = device.store().current_policy().unwrap().unwrap().pid;
    let prepared = device.prepare(1000).unwrap();
    // The first two steps change nothing.
    assert_nothing_signed(&device, 500);
    let (su, manifest) = (prepared.su.clone(), prepared.manifest.clone());
    let signed = device.sign(1500, prepared).unwrap();
    assert_eq!(signed.su, su);
    assert_eq!(signed.signature, seed(0).sign(&su));
    assert_eq!(signed.manifest, manifest);
    let release = Release {
        ppid,
        rqid: digest(7),
        key_id: device.key().unwrap(),
        reason: None,
    };
    assert_eq!(device.releases(), [(Time(1500), release)]);
    assert_eq!(device.watermark(), Some(Time(1500)));
}

#[test]
fn the_snapshot_is_not_taken_before_the_watermark() {
    let device = Device::empty();
    let mut store = device.store();
    store.begin(|| Time(1000)).unwrap().commit().unwrap();
    drop(store);
    // Before the question whether there is a policy.
    refused!(device.prepare(999), Refusal::Clock);
    refused!(device.prepare(1000), Refusal::NoPolicy);
}

#[test]
fn a_quote_is_signed_until_its_term_ends() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    refused!(device.sign(2000, prepared), Refusal::Changed);
    assert_nothing_signed(&device, 500);
    let prepared = device.prepare(1000).unwrap();
    device.sign(1999, prepared).unwrap();
}

#[test]
fn a_released_unit_is_signed_while_the_policy_is_fresh() {
    let device = Device::empty();
    device.publish(500, &policy(1000));
    device.add_key(500, 0);
    device.ask(500, 7, true);
    let prepared = device.prepare(1000).unwrap();
    refused!(device.sign(1500, prepared), Refusal::Changed);
    assert_nothing_signed(&device, 500);
    let prepared = device.prepare(1000).unwrap();
    device.sign(1499, prepared).unwrap();
}

/// The user types the password while the term of the quote, 2000, comes.
#[test]
fn the_term_is_checked_after_the_wait_for_the_key_store() {
    let device = Device::ready();
    device.wait.set(500);
    let prepared = device.prepare(1000).unwrap();
    refused!(device.sign(1500, prepared), Refusal::Changed);
    assert_nothing_signed(&device, 500);
    let prepared = device.prepare(1000).unwrap();
    device.sign(1499, prepared).unwrap();
    assert_eq!(device.watermark(), Some(Time(1999)));
}

/// Otherwise the reason `stale_policy` could never be given (DECISION §78).
#[test]
fn a_withheld_unit_is_signed_under_a_policy_that_is_not_fresh() {
    let device = Device::ready();
    let prepared = device.prepare(5500).unwrap();
    device.sign(9000, prepared).unwrap();
    let releases = device.releases();
    assert_eq!(releases[0].1.reason, Some(UnitRefusal::StalePolicy));
}

/// The core saves only a unit with a quote.
#[test]
fn a_signed_unit_tells_whether_it_has_a_quote() {
    let device = Device::ready();
    let quote = |pid, preq| {
        SkeletonItem::Quote(QuoteItem {
            pid: PropId(pid),
            ev: device.entry.id,
            off: 0,
            len: 3,
            preq,
        })
    };
    let released = || quote(1, None);
    // No Anchor names its page.
    let withheld = || {
        let page = PageRequest {
            fac: FacId(device.entry.obj.0),
            fallback: false,
        };
        quote(2, Some(page))
    };
    let has_quote = |t, skeleton: &[u8]| {
        let prepared = device.prepare_skeleton(t, skeleton).unwrap();
        device.sign(t, prepared).unwrap().has_quote
    };
    for (items, expected) in [
        (vec![released()], true),
        (vec![withheld()], false),
        (vec![released(), withheld()], true),
        (vec![withheld(), released()], true),
    ] {
        let uid = UnitId(0);
        let skeleton = Skeleton { uid, items };
        let bytes = write_skeleton(&skeleton).unwrap();
        assert_eq!(has_quote(1000, &bytes), expected, "{skeleton:?}");
    }
    assert!(!has_quote(1000, b"?"));
    // The policy has ended.
    assert!(!has_quote(5500, &device.skeleton(true)));
}

#[test]
fn an_unreadable_skeleton_is_answered_with_a_signature() {
    let device = Device::ready();
    let prepared = device.prepare_skeleton(1000, b"?").unwrap();
    device.sign(1000, prepared).unwrap();
    let releases = device.releases();
    assert_eq!(releases[0].1.reason, Some(UnitRefusal::MalformedUnit));
}

#[test]
fn a_translation_is_refused() {
    let device = Device::ready();
    let bytes = translation();
    let refused = device.prepare_skeleton(1000, &bytes);
    refused!(refused, Refusal::Translation);

    // The request is looked for before the skeleton is read.
    let refused = device.prepare_request(1000, digest(8), &bytes);
    refused!(refused, Refusal::NoRequest);
}

/// The first key deletes the requests made before it, as every new one does.
#[test]
fn only_a_stored_request_is_answered_and_only_by_a_key() {
    let device = Device::empty();
    device.ask(500, 7, true);
    refused!(device.prepare(1000), Refusal::NoPolicy);
    device.publish(500, &policy(5000));
    refused!(device.prepare(1000), Refusal::NoRequest);
    assert_eq!(device.key(), None);
    device.add_key(500, 0);
    refused!(device.prepare(1000), Refusal::NoRequest);
    device.ask(500, 7, true);
    device.prepare(1000).unwrap();
}

#[test]
fn the_clock_has_gone_back_before_the_snapshot() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    // The watermark, 500, would let it pass.
    refused!(device.sign(999, prepared), Refusal::Clock);
    assert_nothing_signed(&device, 500);
    let prepared = device.prepare(1000).unwrap();
    device.sign(1000, prepared).unwrap();
}

#[test]
fn the_clock_has_gone_back_before_another_transition() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.publish(1200, &next_policy());
    // Before the question whether the policy is the same.
    refused!(device.sign(1100, prepared), Refusal::Clock);
    assert_nothing_signed(&device, 1200);
}

/// The key and the policy were changed at 600, after the watermark but before the snapshot.
#[test]
fn a_clock_behind_the_snapshot_is_named_before_a_changed_key_or_policy() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.add_key(600, 1);
    refused!(device.sign(999, prepared), Refusal::Clock);

    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.publish(600, &next_policy());
    refused!(device.sign(999, prepared), Refusal::Clock);
}

/// The key was replaced, the policy is another one, and the clock has gone back.
#[test]
fn a_closed_key_store_is_named_before_all_the_rest() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.add_key(1000, 1);
    device.publish(1000, &next_policy());
    device.fault.set(Fault::Closed);
    refused!(device.sign(999, prepared), Refusal::KeyUnavailable);
    assert_nothing_signed(&device, 1000);
}

#[test]
fn a_lost_key_is_named_before_the_clock_and_a_changed_policy() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.publish(1000, &next_policy());
    device.seeds.borrow_mut().clear();
    refused!(device.sign(999, prepared), Refusal::KeyLost);
    assert_nothing_signed(&device, 1000);
}

/// The user types the password meanwhile.
#[test]
fn what_another_thread_changes_during_the_wait_for_the_key_store_is_seen() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    *device.before_get.borrow_mut() = Some(Box::new(|device| {
        device.publish(1000, &next_policy());
    }));
    refused!(device.sign(1000, prepared), Refusal::Changed);

    // The seed of the old key is removed, or it is still there.
    for removed in [true, false] {
        let device = Device::ready();
        let prepared = device.prepare(1000).unwrap();
        *device.before_get.borrow_mut() = Some(Box::new(move |device| {
            if removed {
                device.seeds.borrow_mut().clear();
            }
            device.add_key(1000, 1);
        }));
        refused!(device.sign(1000, prepared), Refusal::KeyChanged);
    }
}

#[test]
fn a_new_policy_leaves_the_old_units_unsigned() {
    for t in [1000, 5500] {
        let device = Device::ready();
        let prepared = device.prepare(t).unwrap();
        // The second unit is withheld: the policy has to be the same for it too.
        assert_eq!(prepared.release.reason.is_some(), t == 5500);
        device.publish(t, &next_policy());
        refused!(device.sign(t, prepared), Refusal::Changed);
        assert_nothing_signed(&device, t);
    }
}

#[test]
fn a_replaced_key_is_told_from_a_lost_one() {
    // The seed of the old key is removed.
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.replace_lost_key(1000);
    refused!(device.sign(1000, prepared), Refusal::KeyChanged);
    assert_nothing_signed(&device, 1000);

    // It is still there.
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.add_key(1000, 1);
    refused!(device.sign(1001, prepared), Refusal::KeyChanged);
    assert_nothing_signed(&device, 1000);
}

#[test]
fn a_replaced_key_is_named_before_a_changed_policy_or_an_ended_term() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.add_key(1000, 1);
    device.publish(1000, &next_policy());
    refused!(device.sign(2000, prepared), Refusal::KeyChanged);
}

#[test]
fn a_seed_that_is_missing_or_of_another_key_is_a_lost_key() {
    let device = Device::ready();
    let key = device.key().unwrap();
    device.seeds.borrow_mut().remove(&key);
    let prepared = device.prepare(1000).unwrap();
    refused!(device.sign(1000, prepared), Refusal::KeyLost);
    let other = *seed(1).as_bytes();
    device.seeds.borrow_mut().insert(key, other);
    let prepared = device.prepare(1000).unwrap();
    refused!(device.sign(1000, prepared), Refusal::KeyLost);
    assert_nothing_signed(&device, 500);
}

/// Not `KeyChanged` or `NoRequest`, after which the caller tries again, nor a success, after
/// which it takes the key for created or replaced.
#[test]
fn a_database_that_cannot_name_the_current_key_has_failed() {
    let prepared = Device::ready().prepare(1000).unwrap();
    // The key_id is not the address of the key.
    let device = Device::with_schema(
        "DROP TRIGGER release_key_time;
         INSERT INTO release_key (key_id, public, t) VALUES (zeroblob(32), zeroblob(32), 0);",
    );
    device.publish(500, &policy(5000));
    for refused in [
        device.sign(1000, prepared).map(|_| ()),
        device.prepare(1000).map(|_| ()),
        device.ensure_key(1000),
        device.replace_key(1000),
    ] {
        refused!(refused, Refusal::Store(Error::Corrupt("key_id")));
    }
}

/// Nor is it asked twice: the second window with the password would open.
#[test]
fn a_closed_key_store_changes_nothing() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    device.fault.set(Fault::ClosedOnce);
    refused!(device.sign(1000, prepared), Refusal::KeyUnavailable);
    assert_nothing_signed(&device, 500);
    let prepared = device.prepare(1000).unwrap();
    device.sign(1000, prepared).unwrap();
}

#[test]
fn without_a_commit_there_is_no_signature() {
    let device = Device::with_failing_commit("audit_log", "NEW.event = 4");
    device.get_ready();
    let prepared = device.prepare(1000).unwrap();
    let signed = device.sign(1000, prepared);
    refused!(signed, Refusal::Store(Error::Sqlite(_)));
    assert_nothing_signed(&device, 500);
}

/// An unfinished transition was rolled back when that thread left it.
#[test]
fn a_panic_of_another_thread_does_not_close_the_release() {
    let device = Device::ready();
    std::thread::scope(|scope| {
        let store = &device.store;
        let thread = scope.spawn(move || {
            let mut store = store.lock().unwrap();
            let _transition = store.begin(|| Time(3000)).unwrap();
            panic!("a panic of the test");
        });
        assert!(thread.join().is_err());
    });
    assert!(device.store.is_poisoned());
    let prepared = device.prepare(1000).unwrap();
    device.sign(1000, prepared).unwrap();
    device.replace_lost_key(1000);
    device.ensure_key(1000).unwrap();
}

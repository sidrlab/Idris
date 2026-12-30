// SPDX-License-Identifier: MPL-2.0
//! The creation and the replacement of the release key (docs/specs/signer.md, «Ключ»).

use idris_core::*;
use idris_storage::Error;

use super::device::{Device, Fault};
use super::{hex, policy, record, refused, seed};
use crate::{Refusal, Seed};

/// Adding the key number `n` fails at COMMIT.
fn with_failing_key(n: u32) -> Device {
    let when = format!("(SELECT count(*) FROM release_key) = {n}");
    Device::with_failing_commit("release_key", &when)
}

/// The current key is the one of the seed that is in the key store under its key_id.
#[track_caller]
fn assert_key_works(device: &Device, t: u64) {
    let key = device.store().current_release_key().unwrap().unwrap();
    let kept = Seed::from_slice(&device.seeds.borrow()[&key.key_id]).unwrap();
    assert_eq!(kept.public(), key.public);
    let prepared = device.prepare(t).unwrap();
    device.sign(t, prepared).unwrap();
}

#[test]
fn the_first_release_creates_the_key() {
    let device = Device::empty();
    device.publish(500, &policy(5000));
    let prepared = device.prepare(1000).unwrap();
    assert_eq!(device.kept(), [device.key().unwrap()]);
    // The creation is a transition with its own moment.
    assert_eq!(device.watermark(), Some(Time(1000)));
    device.sign(1000, prepared).unwrap();
    assert_key_works(&device, 1000);
}

/// The key store waits for the user twice: for `put` and for `get`.
#[test]
fn the_unit_is_of_a_moment_after_the_creation_of_the_key() {
    let device = Device::empty();
    device.publish(500, &policy(5000));
    device.wait.set(100);
    let prepared = device.prepare(1000).unwrap();
    assert_eq!(prepared.t_s, Time(1200));
    assert_eq!(device.watermark(), Some(Time(1200)));
}

#[test]
fn the_next_release_takes_the_same_key() {
    let device = Device::empty();
    device.publish(500, &policy(5000));
    device.prepare(1000).unwrap();
    let key = device.key();
    device.prepare(1001).unwrap();
    assert_eq!(device.key(), key);
    assert_eq!(device.kept().len(), 1);
}

#[test]
fn without_a_policy_no_key_is_created() {
    let device = Device::empty();
    refused!(device.prepare(1000), Refusal::NoPolicy);
    assert_eq!(device.key(), None);
    assert_eq!(device.kept(), []);
}

#[test]
fn the_first_key_waits_for_an_open_key_store() {
    let device = Device::empty();
    device.publish(500, &policy(5000));
    device.fault.set(Fault::Closed);
    for t in [1000, 1001] {
        refused!(device.prepare(t), Refusal::KeyUnavailable);
        assert_eq!(device.key(), None);
        assert_eq!(device.watermark(), Some(Time(500)));
    }
    device.fault.set(Fault::None);
    device.prepare(1002).unwrap();
    assert_key_works(&device, 1002);
}

/// The public key reaches the database only after its seed was read back.
#[test]
fn a_seed_that_is_not_read_back_makes_no_key() {
    for fault in [Fault::Forgets, Fault::Changes] {
        let device = Device::empty();
        device.publish(500, &policy(5000));
        device.fault.set(fault);
        refused!(device.prepare(1000), Refusal::KeyUnavailable);
        assert_eq!(device.key(), None, "{fault:?}");

        let device = Device::ready();
        let key = device.key();
        device.fault.set(fault);
        refused!(device.replace_key(1000), Refusal::KeyUnavailable);
        assert_eq!(device.key(), key, "{fault:?}");
        device.fault.set(Fault::None);
        assert_key_works(&device, 1000);
    }
}

/// Two threads release for the first time together.
#[test]
fn a_key_that_another_thread_has_created_first_is_taken() {
    let device = Device::empty();
    device.publish(500, &policy(5000));
    *device.meanwhile.borrow_mut() = Some(Box::new(|device| {
        device.add_key(1000, 0);
    }));
    let prepared = device.prepare(1000).unwrap();
    let key = record(0).key_id;
    assert_eq!(device.key(), Some(key));
    assert_eq!(prepared.release.key_id, key);
    // The seed that is of no use is not left behind.
    assert_eq!(device.kept(), [key]);
    assert_key_works(&device, 1000);
}

/// The outcome of a failed COMMIT may be unknown: without its seed the key would be lost.
#[test]
fn the_seed_stays_when_the_database_has_failed() {
    let device = with_failing_key(1);
    device.publish(500, &policy(5000));
    refused!(device.prepare(1000), Refusal::Store(Error::Sqlite(_)));
    assert_eq!(device.key(), None);
    assert_eq!(device.kept().len(), 1);
}

#[test]
fn a_replaced_key_is_followed_by_the_removal_of_its_seed() {
    let device = Device::ready();
    let old = device.key().unwrap();
    device.replace_key(1000).unwrap();
    let new = device.key().unwrap();
    assert_ne!(new, old);
    assert_eq!(device.kept(), [new]);
    assert_eq!(device.watermark(), Some(Time(1000)));
    assert_key_works(&device, 1000);
}

#[test]
fn a_lost_key_is_replaced_only_on_command() {
    let device = Device::ready();
    device.seeds.borrow_mut().clear();
    let old = device.key();
    let prepared = device.prepare(1000).unwrap();
    refused!(device.sign(1000, prepared), Refusal::KeyLost);
    assert_eq!((device.key(), device.kept()), (old, vec![]));
    device.replace_key(1000).unwrap();
    assert_key_works(&device, 1000);
}

/// V4 does not trust the old key any more, whether its seed is there or not.
#[test]
fn a_key_is_replaced_even_if_the_old_seed_cannot_be_removed() {
    let device = Device::ready();
    let old = device.key();
    device.fault.set(Fault::KeepsAll);
    device.replace_key(1000).unwrap();
    assert_ne!(device.key(), old);
    assert_eq!(device.kept().len(), 2);
    assert_key_works(&device, 1000);
}

/// The key 1 has replaced the key 0 while the key store took the new seed.
#[test]
fn the_removed_seed_is_that_of_the_key_that_was_current_in_the_transition() {
    let device = Device::ready();
    let first = device.key().unwrap();
    *device.meanwhile.borrow_mut() = Some(Box::new(|device| {
        device.add_key(1000, 1);
    }));
    device.replace_key(1000).unwrap();
    let mut expected = [first, device.key().unwrap()];
    expected.sort();
    assert_eq!(device.kept(), expected);
}

#[test]
fn a_key_that_was_not_replaced_keeps_its_seed() {
    // The key store is closed.
    let device = Device::ready();
    let key = device.key();
    device.fault.set(Fault::Closed);
    refused!(device.replace_key(1000), Refusal::KeyUnavailable);
    device.fault.set(Fault::None);
    assert_eq!(device.key(), key);
    assert_key_works(&device, 1000);

    // The clock is behind the watermark, 1000 now.
    refused!(device.replace_key(999), Refusal::Clock);
    assert_eq!(device.key(), key);
    assert_key_works(&device, 1000);

    // The database fails.
    let device = with_failing_key(2);
    device.accept_policy_and_key();
    let key = device.key();
    refused!(device.replace_key(1000), Refusal::Store(Error::Sqlite(_)));
    assert_eq!(device.key(), key);
    assert_key_works(&device, 1000);
}

/// The database cannot tell that these bytes are no key, the crate does.
#[test]
fn a_stored_key_that_cannot_be_trusted_is_refused() {
    // The point of order 1; y = 2, which no point has.
    for first in [1, 2] {
        let mut public = [0; 32];
        public[0] = first;
        let device = Device::empty();
        device.publish(500, &policy(5000));
        device.add_public_key(500, &public);
        let prepared = device.prepare(1000);
        refused!(prepared, Refusal::Store(Error::Corrupt("release key")));
    }
}

/// Neither its bytes nor their hexadecimal digits: in the database, its WAL and whatever
/// else is in the folder.
#[test]
fn the_seed_is_in_no_file() {
    let device = Device::ready();
    device.replace_key(1000).unwrap();
    assert_key_works(&device, 1000);
    let mut secrets = vec![hex(super::SEEDS[0])];
    secrets.extend(device.seeds.borrow().values().map(|seed| seed.to_vec()));
    assert_eq!(secrets.len(), 2);
    let public = seed(0).public();
    let mut found = false;
    for file in std::fs::read_dir(&device.dir).unwrap() {
        let path = file.unwrap().path();
        let bytes = std::fs::read(&path).unwrap();
        let has = |part: &[u8]| bytes.windows(part.len()).any(|window| window == part);
        for secret in &secrets {
            let digits: String = secret.iter().map(|b| format!("{b:02x}")).collect();
            assert!(!has(secret), "{path:?}");
            assert!(!has(digits.as_bytes()), "{path:?}");
            assert!(!has(digits.to_uppercase().as_bytes()), "{path:?}");
        }
        found |= has(&public);
    }
    // The public key is found, so the search sees what is written.
    assert!(found);
}

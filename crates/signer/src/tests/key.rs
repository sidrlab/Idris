// SPDX-License-Identifier: MPL-2.0
//! The creation and the replacement of the release key (docs/specs/signer.md, «Ключ»).

use idris_core::*;
use idris_storage::Error;

use super::device::{Device, Fault};
use super::{digest, hex, policy, record, refused, seed, translation};
use crate::{Refusal, Seed};

/// Adding the key number `n` fails at COMMIT.
fn with_failing_key(n: u32) -> Device {
    let when = format!("(SELECT count(*) FROM release_key) = {n}");
    Device::with_failing_commit("release_key", &when)
}

/// The current key is the one of the seed that is in the key store under its key_id, and it
/// signs the answer to a request.
#[track_caller]
fn assert_key_works(device: &Device, t: u64) {
    let key = device.store().current_release_key().unwrap().unwrap();
    let kept = Seed::from_slice(&device.seeds.borrow()[&key.key_id]).unwrap();
    assert_eq!(kept.public(), key.public);
    let rqid = device.ask(t, 9, true);
    let prepared = device.prepare_request(t, rqid, &device.skeleton(true));
    device.sign(t, prepared.unwrap()).unwrap();
}

/// A device with the policy of the examples and without a key.
fn without_a_key() -> Device {
    let device = Device::empty();
    device.publish(500, &policy(5000));
    device
}

#[test]
fn the_first_key_is_created() {
    let device = without_a_key();
    device.ensure_key(1000).unwrap();
    assert_eq!(device.kept(), [device.key().unwrap()]);
    // The creation is a transition with its own moment.
    assert_eq!(device.watermark(), Some(Time(1000)));
    assert_key_works(&device, 1000);
}

/// The key store waits for the user at every call: `put` and `get`, and before a replacement
/// another `get`.
#[test]
fn a_key_is_of_a_moment_after_the_wait_for_the_key_store() {
    let device = without_a_key();
    device.wait.set(100);
    device.ensure_key(1000).unwrap();
    assert_eq!(device.watermark(), Some(Time(1200)));
    device.replace_lost_key(2000);
    assert_eq!(device.watermark(), Some(Time(2300)));
}

/// Nor is the key store asked for its seed: a lost key is replaced only on command.
#[test]
fn a_key_that_is_there_stays_and_needs_no_key_store() {
    let device = Device::ready();
    let key = device.key();
    for lost in [false, true] {
        if lost {
            device.seeds.borrow_mut().clear();
        }
        let kept = device.kept();
        device.fault.set(Fault::Closed);
        device.wait.set(1);
        device.ensure_key(1000).unwrap();
        assert_eq!(device.waited.get(), 0, "the key store was asked");
        assert_eq!((device.key(), device.kept()), (key, kept));
        assert_eq!(device.watermark(), Some(Time(500)));
    }
}

#[test]
fn the_first_key_waits_for_an_open_key_store() {
    let device = without_a_key();
    device.fault.set(Fault::Closed);
    for t in [1000, 1001] {
        refused!(device.ensure_key(t), Refusal::KeyUnavailable);
        assert_eq!(device.key(), None);
        assert_eq!(device.watermark(), Some(Time(500)));
    }
    device.fault.set(Fault::None);
    device.ensure_key(1002).unwrap();
    assert_key_works(&device, 1002);
}

/// The user has closed the window with the password: another one does not open by itself,
/// neither to keep the seed nor to read it back.
#[test]
fn a_key_store_that_was_closed_is_not_asked_again_for_a_new_key() {
    for keeping in [true, false] {
        let device = without_a_key();
        if keeping {
            device.fault.set(Fault::ClosedOnce);
        } else {
            let close = |device: &Device| device.fault.set(Fault::ClosedOnce);
            *device.meanwhile.borrow_mut() = Some(Box::new(close));
        }
        refused!(device.ensure_key(1000), Refusal::KeyUnavailable);
        assert_eq!(device.key(), None);
    }
}

/// The public key reaches the database only after its seed was read back.
#[test]
fn a_seed_that_is_not_read_back_makes_no_key() {
    for fault in [Fault::Forgets, Fault::Changes, Fault::ClosesAfterPut] {
        let device = without_a_key();
        device.fault.set(fault);
        refused!(device.ensure_key(1000), Refusal::KeyUnavailable);
        let left = (device.key(), device.watermark());
        assert_eq!(left, (None, Some(Time(500))), "{fault:?}");

        let device = Device::ready();
        let key = device.key();
        device.seeds.borrow_mut().clear();
        device.fault.set(fault);
        refused!(device.replace_key(1000), Refusal::KeyUnavailable);
        let left = (device.key(), device.watermark());
        assert_eq!(left, (key, Some(Time(500))), "{fault:?}");
    }
}

/// Two threads ask for a quote for the first time together.
#[test]
fn a_key_that_another_thread_has_created_first_is_taken() {
    let device = without_a_key();
    *device.meanwhile.borrow_mut() = Some(Box::new(|device| {
        device.add_key(1000, 0);
    }));
    device.ensure_key(1000).unwrap();
    let key = record(0).key_id;
    assert_eq!(device.key(), Some(key));
    // The seed that is of no use is not left behind.
    assert_eq!(device.kept(), [key]);
    assert_key_works(&device, 1000);
}

/// The outcome of a failed COMMIT may be unknown: without its seed the key would be lost.
#[test]
fn the_seed_stays_when_the_database_has_failed() {
    let device = with_failing_key(1);
    device.publish(500, &policy(5000));
    refused!(device.ensure_key(1000), Refusal::Store(Error::Sqlite(_)));
    assert_eq!(device.key(), None);
    assert_eq!(device.kept().len(), 1);
}

/// It is missing, or the one under its name is of another key.
#[test]
fn a_lost_key_is_replaced_on_command() {
    for other in [None, Some(*seed(1).as_bytes())] {
        let device = Device::ready();
        let old = device.key().unwrap();
        device.seeds.borrow_mut().clear();
        device.seeds.borrow_mut().extend(other.map(|b| (old, b)));
        let prepared = device.prepare(1000).unwrap();
        refused!(device.sign(1000, prepared), Refusal::KeyLost);
        assert_eq!(device.key(), Some(old));

        device.replace_key(1000).unwrap();
        let new = device.key().unwrap();
        assert_ne!(new, old);
        // What was under the name of the old key is removed too.
        assert_eq!(device.kept(), [new]);
        assert_eq!(device.watermark(), Some(Time(1000)));
        // The request was of the old key.
        refused!(device.prepare(1000), Refusal::NoRequest);
        assert_key_works(&device, 1000);
    }
}

/// A call from the WebView past the interface would otherwise delete all the saved quotes.
#[test]
fn a_key_that_works_is_not_replaced() {
    let device = Device::ready();
    let (key, kept) = (device.key(), device.kept());
    device.replace_key(1000).unwrap();
    assert_eq!((device.key(), device.kept()), (key, kept));
    assert_eq!(device.watermark(), Some(Time(500)));
    let prepared = device.prepare(1000).unwrap();
    device.sign(1000, prepared).unwrap();
}

/// The user closes the first window with the password and would answer the second one.
#[test]
fn a_key_store_that_was_closed_when_asked_for_the_seed_has_not_lost_it() {
    let device = Device::ready();
    let (key, kept) = (device.key(), device.kept());
    device.fault.set(Fault::ClosedOnce);
    refused!(device.replace_key(1000), Refusal::KeyUnavailable);
    assert_eq!((device.key(), device.kept()), (key, kept));
}

#[test]
fn without_a_key_there_is_nothing_to_replace() {
    let device = without_a_key();
    device.replace_key(1000).unwrap();
    assert_eq!((device.key(), device.kept()), (None, vec![]));
}

/// V4 does not trust the old key any more, whether something is under its name or not.
#[test]
fn a_key_is_replaced_even_if_the_rest_of_the_old_seed_cannot_be_removed() {
    let device = Device::ready();
    let old = device.key().unwrap();
    device.seeds.borrow_mut().insert(old, [0; 32]);
    device.fault.set(Fault::KeepsAll);
    device.replace_key(1000).unwrap();
    assert_ne!(device.key(), Some(old));
    assert_eq!(device.kept().len(), 2);
    assert_key_works(&device, 1000);
}

/// The user has the key replaced twice at once. The requests made since the first
/// replacement stay, and the second call changes nothing.
#[test]
fn a_key_that_another_call_has_replaced_is_not_replaced_again() {
    // The first one ends while the second looks for the old seed, or while it keeps a new one.
    for looking in [true, false] {
        let device = Device::ready();
        device.seeds.borrow_mut().clear();
        let during = if looking {
            &device.before_get
        } else {
            &device.meanwhile
        };
        *during.borrow_mut() = Some(Box::new(|device| {
            device.add_key(1000, 1);
            device.ask(1000, 8, true);
        }));
        device.replace_key(1100).unwrap();
        let key = record(1).key_id;
        assert_eq!((device.key(), device.kept()), (Some(key), vec![key]));
        assert_eq!(device.watermark(), Some(Time(1000)));
        let skeleton = device.skeleton(true);
        let prepared = device.prepare_request(1000, digest(8), &skeleton);
        device.sign(1000, prepared.unwrap()).unwrap();
    }
}

/// So does what is under its name in the key store.
#[test]
fn a_lost_key_that_could_not_be_replaced_stays() {
    let other = *seed(1).as_bytes();
    let rest = |device: &Device, key| device.seeds.borrow().get(&key).copied();

    // Whether it is lost is not known: the key store is closed.
    let device = Device::ready();
    let key = device.key().unwrap();
    device.seeds.borrow_mut().insert(key, other);
    device.fault.set(Fault::Closed);
    refused!(device.replace_key(1000), Refusal::KeyUnavailable);
    device.fault.set(Fault::None);
    // The clock is behind the watermark, 500.
    refused!(device.replace_key(499), Refusal::Clock);
    assert_eq!(device.key(), Some(key));
    assert_eq!(rest(&device, key), Some(other));

    // The database fails.
    let device = with_failing_key(2);
    device.get_ready();
    device.seeds.borrow_mut().insert(key, other);
    refused!(device.replace_key(1000), Refusal::Store(Error::Sqlite(_)));
    assert_eq!(device.key(), Some(key));
    assert_eq!(rest(&device, key), Some(other));
    device.prepare(1000).unwrap();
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
        // Without a request there is nothing to sign with it.
        refused!(device.prepare(1000), Refusal::NoRequest);
        device.ask(500, 7, true);
        // The skeleton is not read before that.
        let prepared = device.prepare_skeleton(1000, &translation());
        refused!(prepared, Refusal::Store(Error::Corrupt("release key")));
    }
}

/// Under another name the seeds of an installed app would not be found.
#[cfg(any(target_os = "linux", target_os = "android"))]
#[test]
fn a_seed_is_named_by_the_digits_of_its_key_id() {
    let mut key_id = digest(0xaf);
    key_id.0[0] = 1;
    let name = format!("01{}af", "0".repeat(60));
    assert_eq!(crate::key::hex(&key_id), name);
}

/// Neither its bytes nor their hexadecimal digits: in the database, its WAL and whatever
/// else is in the folder.
#[test]
fn the_seed_is_in_no_file() {
    let device = Device::ready();
    device.replace_lost_key(1000);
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

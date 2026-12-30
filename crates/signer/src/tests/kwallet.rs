// SPDX-License-Identifier: MPL-2.0
//! The key store on Linux with a real KWallet, a new one for each test:
//! tools/kwallet_runner.py.

use std::collections::HashMap;
use std::process::Command;
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

use dbus_secret_service::{EncryptionType, Error, SecretService};
use idris_codec::release_key_id;
use idris_core::*;

use super::device::{Device, request};
use super::{policy, refused, seed, skeleton, word};
use crate::key::hex;
use crate::secret_service::{CALL, SecretServiceKeys, find};
use crate::{KeyStore, Refusal, Unavailable, prepare, replace_key, sign};

/// Longer than any call here takes.
const LONG: Duration = Duration::from_secs(20);
/// Enough for KWallet to open the window with the password.
const SHORT: Duration = Duration::from_millis(500);

/// The process of this name that tools/kwallet_runner.py has started. Without it the wallet
/// may be the one of the user, and no test may touch that.
fn pid(name: &str) -> String {
    std::env::var(format!("IDRIS_TEST_{name}_PID")).expect("run by tools/kwallet_runner.py")
}

fn keys(limit: Duration) -> SecretServiceKeys {
    pid("KSECRETD");
    SecretServiceKeys::with_limit(limit)
}

#[track_caller]
fn run(command: &str, args: &[&str]) {
    let status = Command::new(command).args(args).status().unwrap();
    assert!(status.success(), "{command} {args:?}");
}

fn close_the_wallet() {
    let service = SecretService::connect(EncryptionType::Plain).unwrap();
    let wallet = service.get_default_collection().unwrap();
    wallet.lock().unwrap();
    assert!(wallet.is_locked().unwrap());
}

/// What the user does by closing the window with the password.
fn close_the_window() {
    let address = std::env::var("DBUS_SESSION_BUS_ADDRESS").unwrap();
    let address = format!("--address={address}");
    let call = [
        "org.kde.ksecretd",
        "/MainApplication",
        "org.qtproject.Qt.QApplication",
    ];
    run(
        "busctl",
        &[&[&address, "call"], &call[..], &["closeAllWindows"]].concat(),
    );
}

fn key_id(key: usize) -> Digest {
    release_key_id(&seed(key).public())
}

/// The bytes of the seed under the name of the key `key`.
#[track_caller]
fn kept(keys: &SecretServiceKeys, key: usize) -> Option<[u8; 32]> {
    keys.get(&key_id(key)).unwrap().map(|seed| *seed.as_bytes())
}

#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_seed_is_kept_until_it_is_removed() {
    let keys = keys(LONG);
    assert_eq!(kept(&keys, 0), None);
    keys.put(&key_id(0), &seed(0)).unwrap();
    keys.put(&key_id(1), &seed(1)).unwrap();
    assert_eq!(kept(&keys, 0), Some(*seed(0).as_bytes()));
    assert_eq!(kept(&keys, 1), Some(*seed(1).as_bytes()));
    keys.delete(&key_id(0)).unwrap();
    assert_eq!(kept(&keys, 0), None);
    assert_eq!(kept(&keys, 1), Some(*seed(1).as_bytes()));
    // There is none.
    keys.delete(&key_id(0)).unwrap();
}

#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_seed_takes_the_place_of_the_one_under_the_same_name() {
    let keys = keys(LONG);
    keys.put(&key_id(0), &seed(0)).unwrap();
    keys.put(&key_id(0), &seed(1)).unwrap();
    assert_eq!(kept(&keys, 0), Some(*seed(1).as_bytes()));
    keys.delete(&key_id(0)).unwrap();
    assert_eq!(kept(&keys, 0), None);
}

/// Seeds of an installed Idris are found by this name: another one would lose them all.
#[test]
#[ignore = "tools/kwallet_runner.py"]
fn the_name_of_a_seed_is_the_key_id_in_hex() {
    let keys = keys(LONG);
    keys.put(&key_id(0), &seed(0)).unwrap();
    let hex_id: String = key_id(0).0.iter().map(|b| format!("{b:02x}")).collect();
    let name = HashMap::from([("org.sidrlab.idris.release-key", hex_id.as_str())]);
    let service = SecretService::connect(EncryptionType::Plain).unwrap();
    let wallet = service.get_default_collection().unwrap();
    let [item] = &wallet.search_items(name).unwrap()[..] else {
        panic!("not one item");
    };
    assert_eq!(item.get_secret().unwrap(), seed(0).as_bytes());

    // Something else than 32 bytes is no seed.
    item.set_secret(&seed(0).as_bytes()[1..], "application/octet-stream")
        .unwrap();
    assert_eq!(kept(&keys, 0), None);
}

/// A window with the password stands open, and no one answers.
#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_closed_wallet_is_unavailable_and_asks_for_the_password_once() {
    let keys = keys(SHORT);
    keys.put(&key_id(0), &seed(0)).unwrap();
    close_the_wallet();
    let begin = Instant::now();
    assert_eq!(keys.get(&key_id(0)).err(), Some(Unavailable));
    assert!(begin.elapsed() >= SHORT);
    let begin = Instant::now();
    assert_eq!(keys.put(&key_id(1), &seed(1)), Err(Unavailable));
    assert_eq!(keys.delete(&key_id(0)), Err(Unavailable));
    assert!(begin.elapsed() < SHORT, "{:?}", begin.elapsed());
}

/// Not `None`, which would mean that the key is lost.
#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_window_closed_by_the_user_is_unavailable() {
    let keys = &keys(LONG);
    keys.put(&key_id(0), &seed(0)).unwrap();
    close_the_wallet();
    let calls: [fn(&SecretServiceKeys) -> bool; 4] = [
        |keys| keys.get(&key_id(0)).is_err(),
        // It is not there, but the wallet is closed.
        |keys| keys.get(&key_id(1)).is_err(),
        |keys| keys.put(&key_id(1), &seed(1)).is_err(),
        |keys| keys.delete(&key_id(0)).is_err(),
    ];
    for (n, call) in calls.into_iter().enumerate() {
        thread::scope(|scope| {
            let refused = scope.spawn(move || call(keys));
            thread::sleep(SHORT);
            assert!(!refused.is_finished(), "the call {n} has not waited");
            close_the_window();
            assert!(refused.join().unwrap(), "the call {n}");
        });
    }
}

/// The user closes the wallet when it was found open and its secret is not read yet: KWallet
/// then gives 0 bytes and no error.
#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_wallet_closed_before_the_seed_is_read_is_unavailable() {
    keys(LONG).put(&key_id(0), &seed(0)).unwrap();
    let service = SecretService::connect(EncryptionType::Plain).unwrap();
    let wallet = service.get_default_collection().unwrap();
    let find = |key| find(&wallet, &hex(&key_id(key)));
    assert!(matches!(find(0), Ok(Some(_))));
    assert!(matches!(find(1), Ok(None)));
    close_the_wallet();
    // One that is there, and one that is not.
    for key in [0, 1] {
        assert!(matches!(find(key), Err(Error::Locked)), "the key {key}");
    }
}

/// The window as the user sees it, with the limit of the product. Which steps the person takes
/// is printed by the tool.
#[test]
#[ignore = "tools/kwallet_runner.py --by-hand"]
fn by_hand_the_password_opens_the_wallet_and_a_closed_window_does_not() {
    pid("KSECRETD");
    let keys = SecretServiceKeys::default();
    keys.put(&key_id(0), &seed(0)).unwrap();
    close_the_wallet();
    assert_eq!(kept(&keys, 0), Some(*seed(0).as_bytes()));
    close_the_wallet();
    let begin = Instant::now();
    assert_eq!(keys.get(&key_id(0)).err(), Some(Unavailable));
    // The person has closed it, not the limit.
    assert!(begin.elapsed() < CALL);
}

/// The library alone would wait without an end, and the key store would be closed until the
/// next start of Idris.
#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_silent_bus_is_given_up_and_the_key_store_works_after_it() {
    let keys = keys(LONG);
    keys.put(&key_id(0), &seed(0)).unwrap();
    run("kill", &["-STOP", &pid("BUS")]);
    let begin = Instant::now();
    assert_eq!(keys.get(&key_id(0)).err(), Some(Unavailable));
    assert!(begin.elapsed() < LONG / 2, "{:?}", begin.elapsed());
    run("kill", &["-CONT", &pid("BUS")]);
    assert_eq!(kept(&keys, 0), Some(*seed(0).as_bytes()));
}

#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_desktop_without_a_key_store_is_unavailable() {
    let keys = keys(LONG);
    keys.put(&key_id(0), &seed(0)).unwrap();
    run("kill", &[&pid("KSECRETD")]);
    assert_eq!(keys.get(&key_id(0)).err(), Some(Unavailable));
    assert_eq!(keys.put(&key_id(0), &seed(0)), Err(Unavailable));
    assert_eq!(keys.delete(&key_id(0)), Err(Unavailable));
}

/// From the first release to the replacement of the key.
#[test]
#[ignore = "tools/kwallet_runner.py"]
fn a_unit_is_signed_with_a_seed_from_the_wallet() {
    let keys = keys(LONG);
    let device = Device::empty();
    device.publish(500, &policy(5000));
    let store: &Mutex<_> = &device.store;
    let (skeleton, entries) = (skeleton(vec![]), [word()]);
    let rq = request(7, &skeleton, &entries);
    let clock = || Time(1000);

    let prepared = prepare(store, &keys, clock, &rq).unwrap();
    let old = device.key().unwrap();
    sign(store, &keys, clock, prepared).unwrap();

    let before = prepare(store, &keys, clock, &rq).unwrap();
    replace_key(store, &keys, clock).unwrap();
    assert_ne!(device.key(), Some(old));
    assert!(keys.get(&old).unwrap().is_none());
    refused!(sign(store, &keys, clock, before), Refusal::KeyChanged);
    let prepared = prepare(store, &keys, clock, &rq).unwrap();
    sign(store, &keys, clock, prepared).unwrap();

    // The user has removed the seed by hand.
    let prepared = prepare(store, &keys, clock, &rq).unwrap();
    keys.delete(&device.key().unwrap()).unwrap();
    refused!(sign(store, &keys, clock, prepared), Refusal::KeyLost);
}

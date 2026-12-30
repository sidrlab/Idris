// SPDX-License-Identifier: MPL-2.0
//! The key store on Linux. How long it is waited for is tested here, without D-Bus; what is
//! kept in it, in kwallet.rs.

use std::sync::mpsc::{self, Receiver, Sender};
use std::thread;
use std::time::{Duration, Instant};

use dbus_secret_service::Error;
use idris_codec::release_key_id;

use crate::secret_service::SecretServiceKeys;
use crate::{KeyStore, Seed, Unavailable};

/// Longer than any call here takes.
const LONG: Duration = Duration::from_secs(20);
const SHORT: Duration = Duration::from_millis(20);

/// A key store that is waited for no longer than `limit`.
fn keys(limit: Duration) -> SecretServiceKeys {
    SecretServiceKeys::with_limit(limit)
}

/// An action that answers `value` after a message or the end of the channel.
fn after<T: Send + 'static>(
    go: Receiver<()>,
    value: T,
) -> impl FnOnce() -> Result<T, Error> + Send + 'static {
    move || {
        let _ = go.recv();
        Ok(value)
    }
}

/// A key store whose last call was given up; it goes on until the sender is dropped.
fn given_up() -> (SecretServiceKeys, Sender<()>) {
    let keys = keys(SHORT);
    let (end, go) = mpsc::channel();
    assert_eq!(keys.ask(after(go, 1)), Err(Unavailable));
    (keys, end)
}

#[test]
fn an_answer_is_given_back_and_an_error_is_unavailable() {
    let keys = keys(LONG);
    // The thread of a call may still run for a moment when its answer is here, about once in
    // 200 calls. The next call must not be refused because of it.
    for n in 0..2000 {
        assert_eq!(keys.ask(move || Ok(n)), Ok(n));
        assert_eq!(keys.ask::<()>(|| Err(Error::Prompt)), Err(Unavailable));
    }
}

/// The library panics on some answers that it does not expect.
#[test]
fn a_panic_is_unavailable_and_the_next_call_works() {
    let keys = keys(LONG);
    assert_eq!(keys.ask::<()>(|| panic!("of the test")), Err(Unavailable));
    assert_eq!(keys.ask(|| Ok(1)), Ok(1));
}

#[test]
fn a_silent_key_store_is_given_up_after_the_limit() {
    let begin = Instant::now();
    let (_keys, _end) = given_up();
    assert!(begin.elapsed() >= SHORT);
    assert!(begin.elapsed() < LONG / 4);
}

/// Otherwise each release would open one more window with the password.
#[test]
fn while_a_call_given_up_goes_on_the_next_one_is_refused_at_once() {
    let (keys, end) = given_up();
    let (began, begins) = mpsc::channel();
    let next = move || {
        let _ = began.send(());
        Ok(2)
    };
    assert_eq!(keys.ask(next), Err(Unavailable));
    assert!(begins.recv().is_err(), "the refused call has begun");
    // The user has answered at last.
    drop(end);
    let begin = Instant::now();
    while keys.ask(|| Ok(3)) != Ok(3) {
        assert!(begin.elapsed() < LONG);
    }
}

/// Two releases at once: the second one is not refused because of the first.
#[test]
fn a_call_waits_for_the_one_of_another_thread() {
    let keys = &keys(LONG);
    let (end, go) = mpsc::channel();
    let (began, begins) = mpsc::channel();
    thread::scope(|scope| {
        let first = scope.spawn(move || {
            keys.ask(move || {
                let _ = began.send(());
                after(go, 1)()
            })
        });
        begins.recv().unwrap();
        let second = scope.spawn(|| keys.ask(|| Ok(2)));
        thread::sleep(SHORT);
        assert!(!second.is_finished());
        drop(end);
        assert_eq!(first.join().unwrap(), Ok(1));
        assert_eq!(second.join().unwrap(), Ok(2));
    });
}

/// It may be a seed, which is wiped when dropped.
#[test]
fn an_answer_that_comes_too_late_is_dropped_at_once() {
    struct Late(Sender<()>);
    impl Drop for Late {
        fn drop(&mut self) {
            let _ = self.0.send(());
        }
    }
    let (dropped, drops) = mpsc::channel();
    let (end, go) = mpsc::channel();
    let keys = keys(SHORT);
    assert!(keys.ask(after(go, Late(dropped))).is_err());
    assert!(drops.try_recv().is_err());
    drop(end);
    assert_eq!(drops.recv_timeout(LONG), Ok(()));
}

/// With the key store of this desktop, for a person: if it is locked, the window with the
/// password opens, and the test passes after the password and fails if the window is closed.
/// A new seed is kept in it for a moment and removed.
///   cargo test -p idris-signer by_hand -- --ignored
#[test]
#[ignore = "by hand, it writes to the key store of the user"]
fn by_hand() {
    let keys = SecretServiceKeys::default();
    let seed = Seed::random().unwrap();
    let key_id = release_key_id(&seed.public());
    keys.put(&key_id, &seed).unwrap();
    let kept = keys.get(&key_id).unwrap().unwrap();
    assert!(kept.as_bytes() == seed.as_bytes());
    keys.delete(&key_id).unwrap();
    assert!(keys.get(&key_id).unwrap().is_none());
}

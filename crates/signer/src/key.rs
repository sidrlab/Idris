// SPDX-License-Identifier: MPL-2.0
//! The release key: where its seed is kept, how the key is created and replaced
//! (docs/specs/signer.md, «Ключ»).

use std::sync::{Mutex, MutexGuard, PoisonError};

use idris_codec::release_key_id;
use idris_core::{Digest, Time};
use idris_storage::Store;

use crate::{Refusal, Seed};

/// The key store of the OS. A seed lies in it under the key_id of its public key.
///
/// The crate never holds the lock of the database during a call, which may wait for the
/// user.
pub trait KeyStore {
    /// Keep `seed` under `key_id`, in place of what is there.
    fn put(&self, key_id: &Digest, seed: &Seed) -> Result<(), Unavailable>;

    /// The seed under `key_id`. `None` if the key store is open and has none there, cannot
    /// decrypt it, or has something else than 32 bytes.
    fn get(&self, key_id: &Digest) -> Result<Option<Seed>, Unavailable>;

    /// Remove the seed under `key_id`. If there is none, it is done.
    fn delete(&self, key_id: &Digest) -> Result<(), Unavailable>;
}

/// The key store is closed or does not answer, or the user has refused to open it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unavailable;

impl From<Unavailable> for Refusal {
    fn from(_: Unavailable) -> Refusal {
        Refusal::KeyUnavailable
    }
}

/// Create the first key at the moment that `clock` gives. If there is a key already, nothing
/// is done and the key store is not asked: that the seed of the key is lost, [`sign`] tells.
///
/// After a success there is a current key, of this call or of another thread. After a refusal
/// this call has made none, except that after [`Refusal::Store`] it may have, if the outcome of
/// the COMMIT is not known.
///
/// [`sign`]: crate::sign
pub fn ensure_key(
    store: &Mutex<Store>,
    keys: &dyn KeyStore,
    clock: impl FnOnce() -> Time,
) -> Result<(), Refusal> {
    if lock(store).current_release_key()?.is_some() {
        return Ok(());
    }
    create_key(store, keys, clock, None)
}

/// Replace the current key if its seed is lost: make a new key the current one at the moment
/// that `clock` gives, then remove what is left of the old seed. With the key the stored
/// requests and units are deleted: V4 would refuse them.
///
/// A success means that there is nothing to replace any more: also if the seed is in its place,
/// there is no key, or another call has replaced the key since its seed was looked for. Then
/// nothing is changed. After a refusal this call has replaced nothing, except that after
/// [`Refusal::Store`] it may have, if the outcome of the COMMIT is not known. That the rest of
/// the old seed could not be removed is not told: no one trusts its key any more.
pub fn replace_key(
    store: &Mutex<Store>,
    keys: &dyn KeyStore,
    clock: impl FnOnce() -> Time,
) -> Result<(), Refusal> {
    let Some(key) = lock(store).current_release_key()? else {
        return Ok(());
    };
    if seed_of(keys, &key.key_id, &key.public)?.is_some() {
        return Ok(());
    }
    create_key(store, keys, clock, Some(key.key_id))
}

/// The seed of the public key `public`, whose key_id is `key_id`; `None` if it is lost: there
/// is none under this key_id, or it is of another key.
pub(crate) fn seed_of(
    keys: &dyn KeyStore,
    key_id: &Digest,
    public: &[u8; 32],
) -> Result<Option<Seed>, Unavailable> {
    let seed = keys.get(key_id)?;
    Ok(seed.filter(|seed| seed.public() == *public))
}

/// Create a key and make it the current one in place of `replaced`, the key_id of the key that
/// was current, or `None` if there was no key. If in the transition another key is current, the
/// new one is of no use and its seed is removed.
///
/// The public key reaches the database after its seed was read back. This does not prove that
/// the seed is on the disk: KWallet writes its file some seconds later, and if it ends before
/// that, the key is lost. A seed without its key may be left behind, and no one uses it: after
/// an error of the database it is not removed, for the COMMIT may have succeeded.
fn create_key(
    store: &Mutex<Store>,
    keys: &dyn KeyStore,
    clock: impl FnOnce() -> Time,
    replaced: Option<Digest>,
) -> Result<(), Refusal> {
    let seed = Seed::random().ok_or(Refusal::KeyUnavailable)?;
    let public = seed.public();
    let key_id = release_key_id(&public);
    keys.put(&key_id, &seed)?;
    if seed_of(keys, &key_id, &public)?.is_none() {
        return Err(Refusal::KeyUnavailable);
    }
    let unused = {
        let mut store = lock(store);
        let mut transition = store.begin(clock)?;
        let current = transition.current_release_key()?;
        if current.map(|key| key.key_id) == replaced {
            transition.add_release_key(&public)?;
            transition.commit()?;
            replaced
        } else {
            Some(key_id)
        }
    };
    if let Some(key_id) = unused {
        // One seed more in the key store does no harm.
        let _ = keys.delete(&key_id);
    }
    Ok(())
}

/// The name of a seed in the key store of the OS.
#[cfg(any(target_os = "linux", target_os = "android"))]
pub(crate) fn hex(key_id: &Digest) -> String {
    key_id.0.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The database. A thread that panicked with it has left nothing half done: its
/// transition was rolled back.
pub(crate) fn lock(store: &Mutex<Store>) -> MutexGuard<'_, Store> {
    store.lock().unwrap_or_else(PoisonError::into_inner)
}

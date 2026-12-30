// SPDX-License-Identifier: MPL-2.0
//! The release key: where its seed is kept, how it is created and replaced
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

/// Make a new key the current one at the moment that `clock` gives, then remove the seed
/// of the previous one. Only for a command of the user: V4 refuses every unit signed
/// before, and each has to be released anew as a new request.
///
/// After a refusal the previous key is still current and has its seed, except that after
/// [`Refusal::Store`] the new key may be the current one, if the outcome of the COMMIT is
/// not known. That the old seed could not be removed is not told: no one trusts its key any
/// more.
pub fn replace_key(
    store: &Mutex<Store>,
    keys: &dyn KeyStore,
    clock: impl FnOnce() -> Time,
) -> Result<(), Refusal> {
    create_key(store, keys, clock, true)
}

/// Create a key and make it the current one, if there is none or if it may `replace` that
/// one. After a success there is a current key, of this call or of another thread.
///
/// The public key reaches the database after its seed was read back. This does not prove that
/// the seed is on the disk: KWallet writes its file some seconds later, and if it ends before
/// that, the key is lost. A seed without its key may be left behind, and no one uses it: after
/// an error of the database it is not removed, for the COMMIT may have succeeded.
pub(crate) fn create_key(
    store: &Mutex<Store>,
    keys: &dyn KeyStore,
    clock: impl FnOnce() -> Time,
    replace: bool,
) -> Result<(), Refusal> {
    let seed = Seed::random().ok_or(Refusal::KeyUnavailable)?;
    let public = seed.public();
    let key_id = release_key_id(&public);
    keys.put(&key_id, &seed)?;
    let kept = keys.get(&key_id)?;
    if kept.is_none_or(|kept| kept.public() != public) {
        return Err(Refusal::KeyUnavailable);
    }
    let unused = {
        let mut store = lock(store);
        let mut transition = store.begin(clock)?;
        match transition.current_release_key()? {
            Some(_) if !replace => Some(key_id),
            previous => {
                transition.add_release_key(&public)?;
                transition.commit()?;
                previous.map(|key| key.key_id)
            }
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

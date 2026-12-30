// SPDX-License-Identifier: MPL-2.0
//! The key store on Linux: the Secret Service of the desktop
//! (docs/specs/signer.md, «Где лежит seed»).

use std::collections::HashMap;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Mutex, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use dbus_secret_service::{Collection, EncryptionType, Error, SecretService};
use idris_core::Digest;
use zeroize::Zeroizing;

use crate::key::hex;
use crate::{KeyStore, Seed, Unavailable};

/// The attribute by which a seed is found; its value is the key_id in hex. With another
/// name the seeds that are kept already would be lost.
const NAME: &str = "org.sidrlab.idris.release-key";
/// What the user sees in the list of secrets.
const LABEL: &str = "Idris release key";
/// As a text the key store might change it.
const CONTENT_TYPE: &str = "application/octet-stream";

/// For the session bus to answer; the library gives each call of the key store as much.
const CONNECTION: Duration = Duration::from_secs(2);
/// For the whole call: enough to type a password. A user who does not see the window gets a
/// refusal after this time, not a release that never ends.
pub(crate) const CALL: Duration = Duration::from_secs(120);

/// The Secret Service of the desktop: GNOME Keyring, KWallet. A seed is a secret of its
/// default collection. If that is locked, the key store itself asks the user for the
/// password, and a call waits for it up to two minutes.
///
/// [`Unavailable`]: the user has not given the password, the key store or the bus does not
/// answer, or there is no default collection. The last call may still wait for the user:
/// then the next one does not begin. That is known only to this value, so a process has one.
pub struct SecretServiceKeys {
    limit: Duration,
    /// The thread of the last call, if that call was given up.
    late: Mutex<Option<JoinHandle<()>>>,
}

impl Default for SecretServiceKeys {
    fn default() -> SecretServiceKeys {
        SecretServiceKeys::with_limit(CALL)
    }
}

impl SecretServiceKeys {
    pub(crate) fn with_limit(limit: Duration) -> SecretServiceKeys {
        SecretServiceKeys {
            limit,
            late: Mutex::new(None),
        }
    }

    /// The answer of `action`, which has a thread of its own: the library waits for the
    /// user without a limit. After `limit` the call is given up, but its thread goes on
    /// until the user has closed the window with the password, and drops its answer. Until
    /// then every other call is refused at once, or each would open one more window. If the
    /// key store ends together with its window, the thread is not told, and every call is
    /// refused until the next start of Idris. A call waits for one of another thread that is
    /// not given up yet.
    pub(crate) fn ask<T: Send + 'static>(
        &self,
        action: impl FnOnce() -> Result<T, Error> + Send + 'static,
    ) -> Result<T, Unavailable> {
        let mut late = self.late.lock().unwrap_or_else(PoisonError::into_inner);
        if late.as_ref().is_some_and(|thread| !thread.is_finished()) {
            return Err(Unavailable);
        }
        let (answer, answers) = mpsc::channel();
        let thread = thread::Builder::new()
            .spawn(move || {
                // The error is dropped here, and so is an answer that no one waits for.
                let _ = answer.send(action().ok());
            })
            .map_err(|_| Unavailable)?;
        match answers.recv_timeout(self.limit) {
            Ok(answer) => answer.ok_or(Unavailable),
            Err(RecvTimeoutError::Timeout) => {
                *late = Some(thread);
                Err(Unavailable)
            }
            // The library has panicked.
            Err(RecvTimeoutError::Disconnected) => Err(Unavailable),
        }
    }
}

impl KeyStore for SecretServiceKeys {
    fn put(&self, key_id: &Digest, seed: &Seed) -> Result<(), Unavailable> {
        let (name, seed) = (hex(key_id), seed.copy());
        self.ask(move || {
            let service = connect()?;
            let secret = seed.as_bytes();
            unlocked(&service)?.create_item(LABEL, named(&name), secret, true, CONTENT_TYPE)?;
            Ok(())
        })
    }

    fn get(&self, key_id: &Digest) -> Result<Option<Seed>, Unavailable> {
        let name = hex(key_id);
        self.ask(move || {
            let service = connect()?;
            find(&unlocked(&service)?, &name)
        })
    }

    fn delete(&self, key_id: &Digest) -> Result<(), Unavailable> {
        let name = hex(key_id);
        self.ask(move || {
            let service = connect()?;
            let collection = unlocked(&service)?;
            for item in collection.search_items(named(&name))? {
                item.delete()?;
            }
            Ok(())
        })
    }
}

/// Without encryption on the bus: docs/specs/signer.md, «Решения».
fn connect() -> Result<SecretService, Error> {
    SecretService::connect_with_connection_timeout(EncryptionType::Plain, CONNECTION)
}

/// The default collection, after the user has unlocked it if it was locked.
fn unlocked(service: &SecretService) -> Result<Collection<'_>, Error> {
    let collection = service.get_default_collection()?;
    collection.ensure_unlocked()?;
    Ok(collection)
}

/// The seed under `name`. That there is none means something only of a collection that is still
/// open: KWallet gives 0 bytes and no error for a secret of a closed one.
pub(crate) fn find(collection: &Collection<'_>, name: &str) -> Result<Option<Seed>, Error> {
    let seed = match collection.search_items(named(name))?.first() {
        Some(item) => Seed::from_slice(&Zeroizing::new(item.get_secret()?)),
        None => None,
    };
    if seed.is_none() && collection.is_locked()? {
        return Err(Error::Locked);
    }
    Ok(seed)
}

fn named(name: &str) -> HashMap<&str, &str> {
    HashMap::from([(NAME, name)])
}

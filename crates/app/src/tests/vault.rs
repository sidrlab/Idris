// SPDX-License-Identifier: MPL-2.0
//! A key store in memory, for the tests of the commands.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use idris_core::Digest;
use idris_signer::{KeyStore, Seed, Unavailable};

/// A key store that is open.
#[derive(Clone, Default)]
pub(super) struct Vault {
    seeds: Arc<Mutex<BTreeMap<Digest, [u8; 32]>>>,
    closed: Arc<Mutex<bool>>,
}

impl Vault {
    pub(super) fn set_closed(&self, closed: bool) {
        *self.closed.lock().unwrap() = closed;
    }

    /// Every seed is lost.
    pub(super) fn lose(&self) {
        self.seeds.lock().unwrap().clear();
    }

    /// The key_id of every seed in it.
    pub(super) fn kept(&self) -> Vec<Digest> {
        self.seeds.lock().unwrap().keys().copied().collect()
    }

    fn opened(&self) -> Result<(), Unavailable> {
        let closed = *self.closed.lock().unwrap();
        if closed { Err(Unavailable) } else { Ok(()) }
    }
}

impl KeyStore for Vault {
    fn put(&self, key_id: &Digest, seed: &Seed) -> Result<(), Unavailable> {
        self.opened()?;
        self.seeds.lock().unwrap().insert(*key_id, *seed.as_bytes());
        Ok(())
    }

    fn get(&self, key_id: &Digest) -> Result<Option<Seed>, Unavailable> {
        self.opened()?;
        let seed = self.seeds.lock().unwrap().get(key_id).copied();
        Ok(seed.and_then(|seed| Seed::from_slice(&seed)))
    }

    fn delete(&self, key_id: &Digest) -> Result<(), Unavailable> {
        self.opened()?;
        self.seeds.lock().unwrap().remove(key_id);
        Ok(())
    }
}

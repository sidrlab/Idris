// SPDX-License-Identifier: MPL-2.0
//! Tests of the parts that the crate does not export.

mod commands;
mod start;
mod wire;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::Duration;

use idris_app::{App, Notice};
use idris_core::Digest;
use idris_signer::{KeyStore, Seed, Unavailable};

/// A new folder for a database, deleted in the end.
struct Folder(PathBuf);

impl Folder {
    fn new() -> Folder {
        static NUMBER: AtomicU32 = AtomicU32::new(0);
        let number = NUMBER.fetch_add(1, Ordering::Relaxed);
        let name = format!("idris-client-{}-{number}", std::process::id());
        let path = std::env::temp_dir().join(name);
        std::fs::create_dir(&path).unwrap();
        Folder(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A key store in memory.
#[derive(Clone, Default)]
struct Vault(Arc<Mutex<BTreeMap<Digest, [u8; 32]>>>);

impl KeyStore for Vault {
    fn put(&self, key_id: &Digest, seed: &Seed) -> Result<(), Unavailable> {
        self.0.lock().unwrap().insert(*key_id, *seed.as_bytes());
        Ok(())
    }

    fn get(&self, key_id: &Digest) -> Result<Option<Seed>, Unavailable> {
        let seed = self.0.lock().unwrap().get(key_id).copied();
        Ok(seed.and_then(|seed| Seed::from_slice(&seed)))
    }

    fn delete(&self, key_id: &Digest) -> Result<(), Unavailable> {
        self.0.lock().unwrap().remove(key_id);
        Ok(())
    }
}

/// The state of the display after the start.
fn started(app: &App) -> Notice {
    let (tell, told) = mpsc::channel();
    app.watch(move |notice| {
        let _ = tell.send(notice);
    });
    loop {
        let notice = told.recv_timeout(Duration::from_secs(60)).unwrap();
        if notice != Notice::Closed(idris_app::Closed::Starting) {
            return notice;
        }
    }
}

// SPDX-License-Identifier: MPL-2.0
//! Helpers shared by the storage tests.
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// A fresh empty directory under the system temp dir, removed on drop.
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(name: &str) -> TempDir {
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "idris-storage-{}-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed),
            name
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        TempDir(dir)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    pub fn db(&self) -> PathBuf {
        self.0.join("core.sqlite")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

use idris_core::{AnchorId, Digest, EvId, PolicyId, Time};
use idris_storage::PolicyRevision;
use sha2::{Digest as _, Sha256};

pub const SCHEMA: u64 = 1;

/// obj(tag, v) prefix of A1-r5 §15: enc_bytes(DS_Tag) ‖ enc_u64(schema).
pub fn obj_prefix(tag: &str, schema: u64) -> Vec<u8> {
    let mut b = (tag.len() as u64).to_be_bytes().to_vec();
    b.extend_from_slice(tag.as_bytes());
    b.extend_from_slice(&schema.to_be_bytes());
    b
}

pub fn sha256(b: &[u8]) -> Digest {
    Digest(Sha256::digest(b).into())
}

pub fn ev(n: u8) -> EvId {
    EvId(Digest([n; 32]))
}

pub fn anchor(n: u8) -> AnchorId {
    AnchorId(Digest([n; 32]))
}

/// A revision of Π whose bytes are the right obj prefix and an opaque body;
/// the store checks only the prefix and the address (S2).
pub fn policy(iss: u64, rve: &[(EvId, u64)], rva: &[(AnchorId, u64)]) -> PolicyRevision {
    let mut body = obj_prefix("idris:e0:policy", SCHEMA);
    body.extend_from_slice(format!("iss={iss} rve={rve:?} rva={rva:?}").as_bytes());
    PolicyRevision {
        pid: PolicyId(sha256(&body)),
        schema: SCHEMA,
        iss: Time(iss),
        delta: 100_000,
        body,
        rve: rve.iter().map(|&(e, t)| (e, Time(t))).collect(),
        rva: rva.iter().map(|&(a, t)| (a, Time(t))).collect(),
    }
}

/// ε of the tests (ticks): large, so only the dedicated test hits it.
pub const EPS: u64 = 1_000_000;

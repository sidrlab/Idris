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

use idris_codec::{Object, write_policy};
use idris_core::{AnchorId, Digest, EvId, PolicyId, Time};
use idris_evidence_core::Policy;

pub fn ev(n: u8) -> EvId {
    EvId(Digest([n; 32]))
}

pub fn anchor(n: u8) -> AnchorId {
    AnchorId(Digest([n; 32]))
}

/// The object of a revision of Π with Δ = [`DELTA`] and these revocations.
pub fn policy(iss: u64, rve: &[(EvId, u64)], rva: &[(AnchorId, u64)]) -> Object {
    policy_with_delta(iss, DELTA, rve, rva)
}

pub fn policy_with_delta(
    iss: u64,
    delta: u64,
    rve: &[(EvId, u64)],
    rva: &[(AnchorId, u64)],
) -> Object {
    write_policy(&Policy {
        pid: PolicyId(Digest([0; 32])),
        iss: Time(iss),
        delta,
        rules: vec![],
        rvb: vec![],
        rvo: vec![],
        rve: rve.iter().map(|&(e, t)| (e, Time(t))).collect(),
        rva: rva.iter().map(|&(a, t)| (a, Time(t))).collect(),
        auth: vec![],
    })
}

pub fn pid(object: &Object) -> PolicyId {
    PolicyId(object.address)
}

pub const DELTA: u64 = 100_000;

/// ε of the tests (ticks): large, so only the dedicated test hits it.
pub const EPS: u64 = 1_000_000;

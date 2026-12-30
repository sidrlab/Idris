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
use idris_core::{AnchorId, BasisId, Digest, EvId, Op, PolicyId, RevId, RuleId, Time};
use idris_evidence_core::{Effect, Pat, Policy, Rule};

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
        rve: rve.iter().map(|&(e, t)| (e, Time(t))).collect(),
        rva: rva.iter().map(|&(a, t)| (a, Time(t))).collect(),
        ..with_rules(iss, delta, vec![])
    })
}

/// Π without revocations.
pub fn with_rules(iss: u64, delta: u64, rules: Vec<Rule>) -> Policy {
    Policy {
        pid: PolicyId(Digest([0; 32])),
        iss: Time(iss),
        delta,
        rules,
        rvb: vec![],
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        auth: vec![],
    }
}

/// The rule `rid` about `op` with `obj` for everyone, in force in [0, `until`).
pub fn rule(rid: u64, eff: Effect, op: Op, obj: RevId, until: u64) -> Rule {
    Rule {
        rid: RuleId(rid),
        eff,
        subj: Pat::Any,
        obj: Pat::OneOf(vec![obj]),
        ter: Pat::Any,
        pur: Pat::Any,
        op,
        prv: Pat::Any,
        basis: BasisId(1),
        from: Time(0),
        until: Time(until),
    }
}

pub fn rev(n: u8) -> RevId {
    RevId(Digest([n; 32]))
}

pub fn pid(object: &Object) -> PolicyId {
    PolicyId(object.address)
}

pub const DELTA: u64 = 100_000;

/// ε of the tests (ticks): large, so only the dedicated test hits it.
pub const EPS: u64 = 1_000_000;

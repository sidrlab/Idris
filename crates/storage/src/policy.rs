// SPDX-License-Identifier: MPL-2.0
//! Publication of Π (ADR-0014 «Проверки при публикации», ADR-0015). Before
//! the transition the codec and evidence-core check the schema and WF_Π and
//! decode rve and rva from the bytes. In the transition the store checks the
//! address (S2), iss ≤ t + ε with the moment t of the transition and that iss
//! is newer than Cur, writes the revision and makes it Cur; the schema
//! refuses a Cur that breaks S9.

use std::collections::BTreeSet;

use idris_core::{AnchorId, EvId, PolicyId, Time};
use sha2::{Digest as _, Sha256};

use crate::transition::time_to_sql;
use crate::{Error, Transition, read_current_policy};

/// DS tag of a policy revision (A1-r5 §15).
const POLICY_TAG: &str = "idris:e0:policy";

/// A revision of Π as the store keeps it: its canonical bytes
/// obj(`idris:e0:policy`, Π without pid) and the fields the store indexes,
/// decoded from those bytes by the codec.
#[derive(Clone, Debug)]
pub struct PolicyRevision {
    pub pid: PolicyId,
    pub schema: u64,
    pub iss: Time,
    /// Π.Δ in ticks.
    pub delta: u64,
    pub body: Vec<u8>,
    pub rve: Vec<(EvId, Time)>,
    pub rva: Vec<(AnchorId, Time)>,
}

/// obj(tag, v) starts with enc_bytes(DS_Tag) ‖ enc_u64(schema) (A1-r5 §15).
pub(crate) fn obj_prefix(tag: &str, schema: u64) -> Vec<u8> {
    let mut b = (tag.len() as u64).to_be_bytes().to_vec();
    b.extend_from_slice(tag.as_bytes());
    b.extend_from_slice(&schema.to_be_bytes());
    b
}

/// S2: the address is the digest of the canonical bytes, recomputed here.
pub(crate) fn address_matches(tag: &str, schema: u64, body: &[u8], addr: &[u8; 32]) -> bool {
    body.starts_with(&obj_prefix(tag, schema)) && <[u8; 32]>::from(Sha256::digest(body)) == *addr
}

fn int(v: u64) -> Result<i64, Error> {
    i64::try_from(v).map_err(|_| Error::OutOfRange)
}

impl Transition<'_> {
    /// Publish a revision of Π and make it Cur. Refused, with the whole
    /// transition, if the address does not match, iss is after t + `eps`
    /// (ε in ticks), iss is not newer than Cur or a revocation of Cur is
    /// dropped or moved later (S9).
    pub fn publish_policy(&mut self, rev: &PolicyRevision, eps: u64) -> Result<(), Error> {
        self.step(|tx, t| {
            if !address_matches(POLICY_TAG, rev.schema, &rev.body, &rev.pid.0.0) {
                return Err(Error::AddressMismatch);
            }
            if rev.iss.0 > t.0.saturating_add(eps) {
                return Err(Error::PolicyFromFuture);
            }
            let cur = read_current_policy(tx)?;
            if cur.is_some_and(|c| rev.iss <= c.iss) {
                return Err(Error::PolicyNotNewer);
            }
            let pid = &rev.pid.0.0[..];
            tx.execute(
                "INSERT INTO policy_revision (pid, schema, iss, delta, body) \
                 VALUES (?1, ?2, ?3, ?4, ?5)",
                rusqlite::params![
                    pid,
                    int(rev.schema)?,
                    time_to_sql(rev.iss)?,
                    int(rev.delta)?,
                    rev.body
                ],
            )?;
            let mut revocations = BTreeSet::new();
            for (e, theta) in &rev.rve {
                revocations.insert((0i64, e.0.0, time_to_sql(*theta)?));
            }
            for (a, theta) in &rev.rva {
                revocations.insert((1i64, a.0.0, time_to_sql(*theta)?));
            }
            let mut insert = tx.prepare(
                "INSERT INTO policy_revocation (pid, list, id, theta) VALUES (?1, ?2, ?3, ?4)",
            )?;
            for (list, id, theta) in &revocations {
                insert.execute(rusqlite::params![pid, list, &id[..], theta])?;
            }
            if cur.is_some() {
                tx.execute("UPDATE current_policy SET pid = ?1", [pid])?;
            } else {
                tx.execute(
                    "INSERT INTO current_policy (one, pid) VALUES (1, ?1)",
                    [pid],
                )?;
            }
            Ok(())
        })?;
        self.record_publication(rev.pid)
    }
}

// SPDX-License-Identifier: MPL-2.0
//! Publication of Π (ADR-0014 «Проверки при публикации», ADR-0015). The store
//! takes iss, Δ, rve and rva from the bytes of the revision, never from the
//! caller, who has checked WF_Π of the same bytes. In the transition it checks
//! the address (S2), that every moment has a place in the schema, iss ≤ t + ε
//! with the moment t of the transition and that iss is newer than Cur, writes
//! the revision and makes it Cur; the schema refuses a Cur that breaks S9.

use std::collections::BTreeSet;

use idris_codec::{Object, SCHEMA, read_policy};

use crate::transition::time_to_sql;
use crate::{Error, Transition, read_current_policy};

fn int(v: u64) -> Result<i64, Error> {
    i64::try_from(v).map_err(|_| Error::OutOfRange)
}

impl Transition<'_> {
    /// Publish the revision of Π whose object is `rev` and make it Cur.
    /// Refused, with the whole transition, if the bytes are not the object of a
    /// policy, the address is not theirs, iss + Δ or the moment of a revocation
    /// is 2^63 or later, iss is after t + `eps` (ε in ticks), iss is not newer
    /// than Cur or a revocation of Cur is dropped or moved later (S9).
    pub fn publish_policy(&mut self, rev: &Object, eps: u64) -> Result<(), Error> {
        let pid = self.step(|tx, t| {
            let pi = read_policy(&rev.bytes).ok_or(Error::NotAPolicy)?;
            if pi.pid.0 != rev.address {
                return Err(Error::AddressMismatch);
            }
            // The end of Fresh. The schema adds iss and Δ up too, and SQLite makes
            // a rounded number of a sum from 2^63 on.
            int(pi.iss.0.checked_add(pi.delta).ok_or(Error::OutOfRange)?)?;
            if pi.iss.0 > t.0.saturating_add(eps) {
                return Err(Error::PolicyFromFuture);
            }
            let cur = read_current_policy(tx)?;
            if cur.is_some_and(|c| pi.iss <= c.iss) {
                return Err(Error::PolicyNotNewer);
            }
            let pid = &pi.pid.0.0[..];
            tx.execute(
                "INSERT INTO policy_revision (pid, schema, iss, delta, body) \
                 VALUES (?1, ?2, ?3, ?4, ?5)",
                rusqlite::params![
                    pid,
                    int(SCHEMA)?,
                    time_to_sql(pi.iss)?,
                    int(pi.delta)?,
                    rev.bytes
                ],
            )?;
            let mut revocations = BTreeSet::new();
            for (e, theta) in &pi.rve {
                revocations.insert((0i64, e.0.0, time_to_sql(*theta)?));
            }
            for (a, theta) in &pi.rva {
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
            Ok(pi.pid)
        })?;
        self.record_publication(pid)
    }
}

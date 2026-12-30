// SPDX-License-Identifier: MPL-2.0
//! Publication of Π (ADR-0014 «Проверки при публикации», ADR-0015). The store
//! takes iss, Δ, rve and rva from the bytes of the revision, never from the
//! caller. In the transition it checks the address (S2), WF_Π, that every moment
//! has a place in the schema, iss ≤ t + ε with the moment t of the transition and
//! that iss is newer than Cur, writes the revision and makes it Cur; the schema
//! refuses a Cur that breaks S9.

use std::collections::BTreeSet;

use idris_codec::{N_MAX, Object, SCHEMA, read_policy};
use idris_core::{Digest, Lang, PurpId, SubjId, TerrId, UnitId};
use idris_evidence_core::{
    Graphemes, Manifest, Policy, ReleaseUnit, RequestContext, Skeleton, UnitRefusal, gate_a,
};

use crate::transition::time_to_sql;
use crate::{Error, Transition, read_current_policy};

fn int(v: u64) -> Result<i64, Error> {
    i64::try_from(v).map_err(|_| Error::OutOfRange)
}

/// For a manifest without entries: it has no window, so the gate never asks, and any answer
/// here would do.
struct NoWindows;

impl Graphemes for NoWindows {
    fn boundary(&self, _: &[char], _: bool, _: bool, _: usize) -> Option<bool> {
        None
    }
}

/// WF_Π (A1-r5 Def. 5.4) as the gate itself checks it: an empty manifest and an empty
/// skeleton pass G1 and G2, and G3 is WF_Π. The other arguments do not matter for it.
fn well_formed(pi: &Policy) -> bool {
    let nothing = Manifest {
        schema: SCHEMA,
        entries: vec![],
        anchors: vec![],
    };
    let anyone = RequestContext {
        subj: SubjId(0),
        ter: TerrId(0),
        pur: PurpId(0),
        loc: Lang(0),
        sel: None,
    };
    let empty = Skeleton {
        uid: UnitId(0),
        items: vec![],
    };
    let kid = Digest([0; 32]);
    let unit = gate_a(
        &NoWindows,
        N_MAX,
        kid,
        &nothing,
        pi,
        &anyone,
        pi.iss,
        Some(&empty),
    );
    unit != ReleaseUnit::Withheld(UnitRefusal::InvalidPolicy)
}

impl Transition<'_> {
    /// Publish the revision of Π whose object is `rev` and make it Cur.
    /// Refused, with the whole transition, if the bytes are not the object of a
    /// policy, the address is not theirs, iss + Δ or the moment of a revocation
    /// is 2^63 or later, the policy violates WF_Π, iss is after t + `eps` (ε in
    /// ticks), iss is not newer than Cur or a revocation of Cur is dropped or
    /// moved later (S9).
    pub fn publish_policy(&mut self, rev: &Object, eps: u64) -> Result<(), Error> {
        let pid = self.step(|tx, t| {
            let pi = read_policy(&rev.bytes).ok_or(Error::NotAPolicy)?;
            if pi.pid.0 != rev.address {
                return Err(Error::AddressMismatch);
            }
            // The end of Fresh. The schema adds iss and Δ up too, and SQLite makes
            // a rounded number of a sum from 2^63 on.
            int(pi.iss.0.checked_add(pi.delta).ok_or(Error::OutOfRange)?)?;
            if !well_formed(&pi) {
                return Err(Error::InvalidPolicy);
            }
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
            // These two lists stay in the bytes alone, for S9 does not ask for them; their
            // moments have the same bound.
            let rvb = pi.rvb.iter().map(|(_, theta)| theta);
            for theta in rvb.chain(pi.rvo.iter().map(|(_, theta)| theta)) {
                time_to_sql(*theta)?;
            }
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

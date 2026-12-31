// SPDX-License-Identifier: MPL-2.0
//! The cleanup (docs/specs/book-package.md «Очистка», ADR-0015): the texts that Cur no
//! longer allows to store are deleted, and their traces in the files of the database too. So
//! are the saved units alone, if Cur allows the text but not to keep them.

use idris_core::{Context, Op, RevId, Time};
use idris_evidence_core::{PolicyDecision, pep_answer};
use rusqlite::Connection;

use crate::audit::{CLEANUP, Cleanup, UNITS_CLEANUP, record_cleanup};
use crate::snapshot::read_policy_of_cur;
use crate::unit::{delete_units, has_units};
use crate::{Error, Store, Transition, digest_from_sql};

/// The answer to [`Store::cleanup`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cleaned {
    /// The moment of the next cleanup, `None` if no change ahead is known.
    pub next: Option<Time>,
    /// Whether a text or a unit was deleted.
    pub deleted: bool,
}

/// The last moment that the store holds, 2⁶³ − 1.
const LAST: u64 = i64::MAX.unsigned_abs();

impl Store {
    /// Delete every text whose storage Cur does not allow in the context `ctx` at the moment
    /// of this transition, each with its Entries, requests and units, and the PDFs that no text
    /// refers to any more. Of a text whose storage is allowed, but not cache, only the units
    /// are deleted. Each deletion has its record in AuditLog. The addresses, the Anchors,
    /// Provenance and the manifests stay. The next cleanup is at the first known change ahead
    /// of the right to storage or cache of the texts that are left.
    ///
    /// A policy that has ended or has not begun deletes nothing by that alone, but its
    /// revocations and the ends of its rules count. The texts are not read, so a damaged one
    /// is deleted too.
    ///
    /// After COMMIT the WAL is written back and cut, even if nothing was deleted: the last
    /// cleanup may have been stopped before that. If this fails, as with
    /// [`Error::Checkpoint`], a deleted text may still be in the files, and the cleanup has
    /// to be repeated.
    pub fn cleanup(
        &mut self,
        clock: impl FnOnce() -> Time,
        ctx: &Context,
    ) -> Result<Cleaned, Error> {
        let mut tr = self.begin(clock)?;
        let cleaned = tr.clean(ctx)?;
        tr.commit()?;
        checkpoint(&self.conn)?;
        Ok(cleaned)
    }
}

impl Transition<'_> {
    pub(crate) fn clean(&mut self, ctx: &Context) -> Result<Cleaned, Error> {
        self.step(|tx, t| {
            // Without Cur there was no import, so there are no texts.
            let Some(mut pi) = read_policy_of_cur(tx)? else {
                return Ok(Cleaned {
                    next: None,
                    deleted: false,
                });
            };
            // The lease is never after iss + Δ, so in a policy that has ended it would hide the
            // changes ahead. Neither the outcome nor the moments of the changes depend on Δ
            // (A1-r5 Def. 5.3, 5.4). Such a copy looks fresh, so it does not leave this
            // function. Cur has iss + Δ < 2⁶³, `publish_policy` checks that. A mutant with a
            // longer Δ survives: the lease is a least moment, and `next` starts at LAST.
            pi.delta = LAST - pi.iss.0;
            let mut next = LAST;
            let (mut text_deleted, mut units_deleted) = (false, false);
            for obj in stored_texts(tx)? {
                let answer = |op| pep_answer(&pi, ctx, obj, op, t);
                let reason = |outcome| Cleanup {
                    ctx: *ctx,
                    obj,
                    ppid: pi.pid,
                    outcome,
                };
                let (storage, cache) = (answer(Op::Storage), answer(Op::Cache));
                if storage.outcome != PolicyDecision::Allow {
                    record_cleanup(tx, t, CLEANUP, &reason(storage.outcome))?;
                    // What refers to a row goes before it.
                    delete_units(tx, obj)?;
                    for table in ["quote_request", "entry", "text_revision"] {
                        let sql = format!("DELETE FROM {table} WHERE rev = ?1");
                        tx.execute(&sql, [&obj.0.0[..]])?;
                    }
                    text_deleted = true;
                    continue;
                }
                // The lease of cache counts with every outcome and also without units: one may
                // be saved before the next cleanup.
                next = next.min(storage.lease.0).min(cache.lease.0);
                if cache.outcome != PolicyDecision::Allow && has_units(tx, obj)? {
                    record_cleanup(tx, t, UNITS_CLEANUP, &reason(cache.outcome))?;
                    delete_units(tx, obj)?;
                    units_deleted = true;
                }
            }
            // A PDF is left without a text only by a deletion above. If a damaged `obj` hides
            // the text, the schema would refuse to delete the PDF, and every cleanup would fail.
            if text_deleted {
                tx.execute(
                    "DELETE FROM facsimile_revision \
                     WHERE fac NOT IN (SELECT obj FROM text_revision)",
                    [],
                )?;
            }
            Ok(Cleaned {
                next: (next != LAST).then_some(Time(next)),
                deleted: text_deleted || units_deleted,
            })
        })
    }
}

fn stored_texts(conn: &Connection) -> Result<Vec<RevId>, Error> {
    let mut st = conn.prepare("SELECT rev FROM text_revision ORDER BY rev")?;
    let rows = st.query_map([], |r| r.get::<_, Vec<u8>>(0))?;
    rows.map(|rev| Ok(RevId(digest_from_sql(&rev?)?))).collect()
}

/// Write the WAL back into the database and cut it to nothing. [`Error::Checkpoint`] if
/// SQLite says that a part is left; when all is done, its three numbers are 0.
pub(crate) fn checkpoint(conn: &Connection) -> Result<(), Error> {
    let answer: (i64, i64, i64) = conn.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |r| {
        Ok((r.get(0)?, r.get(1)?, r.get(2)?))
    })?;
    if answer != (0, 0, 0) {
        return Err(Error::Checkpoint);
    }
    Ok(())
}

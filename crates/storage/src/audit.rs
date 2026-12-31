// SPDX-License-Identifier: MPL-2.0
//! AuditLog (ADR-0015): the protected audit of A1-r5 §16.4 and the log of
//! decisions of gate and PEP. A record has no text: its fields are numbers and
//! identifiers of fixed width, so source text, questions and search queries
//! cannot get into it (PEP-3).

use idris_core::{Context, Digest, Op, PolicyId, PurpId, RevId, SubjId, TerrId, Time};
use idris_evidence_core::{PepAnswer, PolicyDecision, UnitRefusal, pep_answer};
use rusqlite::{Connection, Row, params};

use crate::snapshot::read_policy_of_cur;
use crate::transition::time_to_sql;
use crate::{Error, Store, Transition, digest_from_sql, time_from_sql};

/// Decide of the PEP for a protected operation (A1-r5 §16.4): the request
/// ⟨c, obj, op⟩, the revision of Π it was evaluated by, the result and its
/// lease (A1-r5 Def. 5.4), which bounds the executions it covers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Decision {
    pub op: Op,
    pub ctx: Context,
    pub obj: RevId,
    pub ppid: PolicyId,
    pub outcome: PolicyDecision,
    pub lease: Time,
}

/// Number of the Decide record in AuditLog (did).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DecisionId(pub u64);

/// What an execution passed on (ADR-0014): the object itself (storage, index,
/// cache), a ReleaseUnit by digest, a range or a page of the object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shown {
    Object,
    Unit(Digest),
    Range { off: u64, len: u64 },
    Page(u64),
}

/// Exec of a protected operation (A1-r5 §16.4), recorded before its
/// irreversible effect (ADR-0015).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Execution {
    pub decision: DecisionId,
    pub ctx: Context,
    pub op: Op,
    pub obj: RevId,
    pub ppid: PolicyId,
    pub shown: Shown,
}

/// A signed release (docs/specs/signer.md): the revision of Π and the key, both the
/// current ones, the request and, if the whole unit is withheld, its Reason. The unit
/// itself is not named, not even by its digest (DECISION §78).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Release {
    pub ppid: PolicyId,
    pub rqid: Digest,
    pub key_id: Digest,
    pub reason: Option<UnitRefusal>,
}

/// A text deleted by the cleanup, or only its units: the outcome, not Allow, of storage or of
/// cache under Cur `ppid`, which may have ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cleanup {
    pub ctx: Context,
    pub obj: RevId,
    pub ppid: PolicyId,
    pub outcome: PolicyDecision,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AuditEvent {
    PolicyPublished {
        ppid: PolicyId,
    },
    Decide {
        id: DecisionId,
        decision: Decision,
    },
    Exec(Execution),
    Release(Release),
    /// The text is deleted with all that was made of it; the outcome is that of storage.
    Cleanup(Cleanup),
    /// Only the units are deleted; the outcome is that of cache.
    UnitsCleanup(Cleanup),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AuditRecord {
    pub seq: u64,
    pub t: Time,
    pub event: AuditEvent,
}

const POLICY_PUBLISHED: i64 = 1;
const DECIDE: i64 = 2;
const EXEC: i64 = 3;
const RELEASE: i64 = 4;
pub(crate) const CLEANUP: i64 = 5;
pub(crate) const UNITS_CLEANUP: i64 = 6;

pub(crate) fn int(v: u64) -> Result<i64, Error> {
    i64::try_from(v).map_err(|_| Error::OutOfRange)
}

/// The number of an outcome in `audit_log`.
fn outcome_number(o: PolicyDecision) -> i64 {
    match o {
        PolicyDecision::Allow => 0,
        PolicyDecision::DenyRule => 1,
        PolicyDecision::DenyRevoked => 2,
        PolicyDecision::Unknown => 3,
    }
}

fn outcome(number: i64) -> Result<PolicyDecision, Error> {
    Ok(match number {
        0 => PolicyDecision::Allow,
        1 => PolicyDecision::DenyRule,
        2 => PolicyDecision::DenyRevoked,
        3 => PolicyDecision::Unknown,
        _ => return Err(Error::Corrupt("outcome")),
    })
}

/// A stored number that is never negative.
pub(crate) fn uint(v: i64) -> Result<u64, Error> {
    u64::try_from(v).map_err(|_| Error::Corrupt("integer"))
}

/// The number of Reason (A1-r5 Def. 9.2). The gate does not give 4, invalid_context.
fn reason_number(r: UnitRefusal) -> i64 {
    match r {
        UnitRefusal::MalformedUnit => 0,
        UnitRefusal::InvalidSnapshot => 1,
        UnitRefusal::InvalidPolicy => 2,
        UnitRefusal::StalePolicy => 3,
        UnitRefusal::InvalidUnit => 5,
    }
}

fn reason(number: i64) -> Result<UnitRefusal, Error> {
    Ok(match number {
        0 => UnitRefusal::MalformedUnit,
        1 => UnitRefusal::InvalidSnapshot,
        2 => UnitRefusal::InvalidPolicy,
        3 => UnitRefusal::StalePolicy,
        5 => UnitRefusal::InvalidUnit,
        _ => return Err(Error::Corrupt("reason")),
    })
}

impl Transition<'_> {
    pub(crate) fn record_publication(&mut self, ppid: PolicyId) -> Result<(), Error> {
        self.step(|tx, t| {
            tx.execute(
                "INSERT INTO audit_log (t, event, ppid) VALUES (?1, ?2, ?3)",
                params![time_to_sql(t)?, POLICY_PUBLISHED, &ppid.0.0[..]],
            )?;
            Ok(())
        })
    }

    /// Decide of the PEP: whether Cur lets `ctx` do `op` with `obj` at the moment of this
    /// transition, and until when, as [`pep_answer`] says. Every outcome is recorded, and
    /// only Allow permits. [`Error::NoPolicy`] if there is no Cur, [`Error::NotFresh`] if
    /// it has ended or has not begun; an operation outside Prot is refused by the schema.
    ///
    /// An operation that has a provider, such as external_model, must not be decided here:
    /// the rules for that provider would not be applied.
    pub(crate) fn decide(
        &mut self,
        op: Op,
        ctx: &Context,
        obj: RevId,
    ) -> Result<(DecisionId, Decision), Error> {
        self.step(|tx, t| {
            let pi = read_policy_of_cur(tx)?.ok_or(Error::NoPolicy)?;
            // Fresh(Π, t): t ∈ [iss, iss + Δ), A1-r5 Def. 5.1.
            if t.0.checked_sub(pi.iss.0).is_none_or(|age| age >= pi.delta) {
                return Err(Error::NotFresh);
            }
            let PepAnswer { outcome, lease } = pep_answer(&pi, ctx, obj, op, t);
            let d = Decision {
                op,
                ctx: *ctx,
                obj,
                ppid: pi.pid,
                outcome,
                lease,
            };
            tx.execute(
                "INSERT INTO audit_log (t, event, op, outcome, ppid, subj, ter, pur, obj, lease) \
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
                params![
                    time_to_sql(t)?,
                    DECIDE,
                    d.op.code(),
                    outcome_number(d.outcome),
                    &d.ppid.0.0[..],
                    &d.ctx.subj.0.to_be_bytes()[..],
                    &d.ctx.ter.0.to_be_bytes()[..],
                    &d.ctx.pur.0.to_be_bytes()[..],
                    &d.obj.0.0[..],
                    time_to_sql(d.lease)?,
                ],
            )?;
            Ok((DecisionId(uint(tx.last_insert_rowid())?), d))
        })
    }

    /// Record that `shown` was passed on under `decision`, as [`Transition::execute`].
    pub(crate) fn execute_allowed(
        &mut self,
        (decision, d): &(DecisionId, Decision),
        shown: Shown,
    ) -> Result<u64, Error> {
        self.execute(&Execution {
            decision: *decision,
            ctx: d.ctx,
            op: d.op,
            obj: d.obj,
            ppid: d.ppid,
            shown,
        })
    }

    /// Record Exec and return the number of its record. Refused unless it refers to an Allow
    /// decision of the same operation, object and context under the same Cur, and t is before
    /// the lease of that decision (PEP-1).
    pub(crate) fn execute(&mut self, e: &Execution) -> Result<u64, Error> {
        self.step(|tx, t| {
            let (unit, off, len, page) = match e.shown {
                Shown::Object => (None, None, None, None),
                Shown::Unit(d) => (Some(d.0), None, None, None),
                Shown::Range { off, len } => (None, Some(int(off)?), Some(int(len)?), None),
                Shown::Page(p) => (None, None, None, Some(int(p)?)),
            };
            tx.execute(
                "INSERT INTO audit_log \
                 (t, event, op, ppid, subj, ter, pur, obj, unit, off, len, page, decision) \
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13)",
                params![
                    time_to_sql(t)?,
                    EXEC,
                    e.op.code(),
                    &e.ppid.0.0[..],
                    &e.ctx.subj.0.to_be_bytes()[..],
                    &e.ctx.ter.0.to_be_bytes()[..],
                    &e.ctx.pur.0.to_be_bytes()[..],
                    &e.obj.0.0[..],
                    unit.as_ref().map(|u| &u[..]),
                    off,
                    len,
                    page,
                    int(e.decision.0)?,
                ],
            )?;
            uint(tx.last_insert_rowid())
        })
    }

    /// Record a release at the moment of this transition. Refused if `ppid` is not Cur
    /// or `key_id` is not the current key.
    pub fn record_release(&mut self, r: &Release) -> Result<(), Error> {
        self.step(|tx, t| {
            tx.execute(
                "INSERT INTO audit_log (t, event, ppid, rqid, key_id, reason) \
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
                params![
                    time_to_sql(t)?,
                    RELEASE,
                    &r.ppid.0.0[..],
                    &r.rqid.0[..],
                    &r.key_id.0[..],
                    r.reason.map(reason_number),
                ],
            )?;
            Ok(())
        })
    }
}

/// Record why a text, [`CLEANUP`], or its units, [`UNITS_CLEANUP`], are deleted. The schema
/// demands it before the deletion.
pub(crate) fn record_cleanup(
    conn: &Connection,
    t: Time,
    event: i64,
    c: &Cleanup,
) -> Result<(), Error> {
    conn.execute(
        "INSERT INTO audit_log (t, event, outcome, ppid, subj, ter, pur, obj) \
         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
        params![
            time_to_sql(t)?,
            event,
            outcome_number(c.outcome),
            &c.ppid.0.0[..],
            &c.ctx.subj.0.to_be_bytes()[..],
            &c.ctx.ter.0.to_be_bytes()[..],
            &c.ctx.pur.0.to_be_bytes()[..],
            &c.obj.0.0[..],
        ],
    )?;
    Ok(())
}

impl Store {
    /// All records of AuditLog in order. History of reading is user data (А4):
    /// it stays on the device.
    pub fn audit_records(&self) -> Result<Vec<AuditRecord>, Error> {
        let mut st = self.conn.prepare(
            "SELECT seq, t, event, op, outcome, ppid, subj, ter, pur, obj, unit, off, len, page, \
             decision, lease, rqid, key_id, reason FROM audit_log ORDER BY seq",
        )?;
        let rows = st.query_map([], |r| Ok(read_record(r)))?;
        rows.map(|r| r?).collect()
    }
}

fn read_record(r: &Row<'_>) -> Result<AuditRecord, Error> {
    let seq = uint(r.get(0)?)?;
    let event: i64 = r.get(2)?;
    let digest = |i: usize| -> Result<Digest, Error> { digest_from_sql(&r.get::<_, Vec<u8>>(i)?) };
    let scalar = |i: usize| -> Result<u64, Error> {
        let b: Vec<u8> = r.get(i)?;
        <[u8; 8]>::try_from(&b[..])
            .map(u64::from_be_bytes)
            .map_err(|_| Error::Corrupt("scalar"))
    };
    let ctx = || -> Result<Context, Error> {
        Ok(Context {
            subj: SubjId(scalar(6)?),
            ter: TerrId(scalar(7)?),
            pur: PurpId(scalar(8)?),
        })
    };
    let op = || -> Result<Op, Error> {
        u8::try_from(r.get::<_, i64>(3)?)
            .ok()
            .and_then(Op::from_code)
            .ok_or(Error::Corrupt("op"))
    };
    let cleanup = || -> Result<Cleanup, Error> {
        Ok(Cleanup {
            ctx: ctx()?,
            obj: RevId(digest(9)?),
            ppid: PolicyId(digest(5)?),
            outcome: outcome(r.get(4)?)?,
        })
    };
    let event = match event {
        POLICY_PUBLISHED => AuditEvent::PolicyPublished {
            ppid: PolicyId(digest(5)?),
        },
        DECIDE => AuditEvent::Decide {
            id: DecisionId(seq),
            decision: Decision {
                op: op()?,
                ctx: ctx()?,
                obj: RevId(digest(9)?),
                ppid: PolicyId(digest(5)?),
                outcome: outcome(r.get(4)?)?,
                lease: Time(uint(r.get(15)?)?),
            },
        },
        EXEC => {
            let shown = if r.get::<_, Option<Vec<u8>>>(10)?.is_some() {
                Shown::Unit(digest(10)?)
            } else if r.get::<_, Option<i64>>(11)?.is_some() {
                Shown::Range {
                    off: uint(r.get(11)?)?,
                    len: uint(r.get(12)?)?,
                }
            } else if r.get::<_, Option<i64>>(13)?.is_some() {
                Shown::Page(uint(r.get(13)?)?)
            } else {
                Shown::Object
            };
            AuditEvent::Exec(Execution {
                decision: DecisionId(uint(r.get(14)?)?),
                ctx: ctx()?,
                op: op()?,
                obj: RevId(digest(9)?),
                ppid: PolicyId(digest(5)?),
                shown,
            })
        }
        RELEASE => AuditEvent::Release(Release {
            ppid: PolicyId(digest(5)?),
            rqid: digest(16)?,
            key_id: digest(17)?,
            reason: r.get::<_, Option<i64>>(18)?.map(reason).transpose()?,
        }),
        CLEANUP => AuditEvent::Cleanup(cleanup()?),
        UNITS_CLEANUP => AuditEvent::UnitsCleanup(cleanup()?),
        _ => return Err(Error::Corrupt("audit event")),
    };
    Ok(AuditRecord {
        seq,
        t: time_from_sql(r.get(1)?)?,
        event,
    })
}

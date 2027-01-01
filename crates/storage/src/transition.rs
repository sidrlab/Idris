// SPDX-License-Identifier: MPL-2.0
//! One accepted transition of the core (ADR-0015 «Линеаризация S11»): a
//! `BEGIN IMMEDIATE` transaction with its moment t. Its first step is the
//! watermark: t < W is refused, otherwise W := t in the same transaction.
//! Dropping a transition without [`Transition::commit`] rolls it back.

use idris_core::Time;
use idris_evidence_core::Policy;
use rusqlite::{Transaction, TransactionBehavior};

use crate::snapshot::read_policy_of_cur;
use crate::{Error, PolicyHead, Store, read_current_policy, read_watermark};

pub struct Transition<'a> {
    pub(crate) tx: Transaction<'a>,
    t: Time,
    /// Set by the first failed step: such a transition is only rolled back.
    poisoned: bool,
}

impl Store {
    /// Begin a transition. Its moment t is read from `clock` after
    /// `BEGIN IMMEDIATE`, so waiting for the store cannot make t stale.
    /// Refused with [`Error::ClockBehindWatermark`] if t is before the
    /// watermark; the database is then left as it was.
    pub fn begin(&mut self, clock: impl FnOnce() -> Time) -> Result<Transition<'_>, Error> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let t = clock();
        let ts = time_to_sql(t)?;
        match read_watermark(&tx)? {
            Some(w) if t < w => return Err(Error::ClockBehindWatermark),
            Some(_) => tx.execute("UPDATE watermark SET t = ?1", [ts])?,
            None => tx.execute("INSERT INTO watermark (one, t) VALUES (1, ?1)", [ts])?,
        };
        Ok(Transition {
            tx,
            t,
            poisoned: false,
        })
    }
}

impl Transition<'_> {
    /// The moment of this transition; every record it writes carries it.
    pub fn time(&self) -> Time {
        self.t
    }

    /// As [`Store::current_policy`], in this transition: with a revision published in it.
    pub fn current_policy(&self) -> Result<Option<PolicyHead>, Error> {
        read_current_policy(&self.tx)
    }

    /// Cur as a whole, read from its bytes, as [`Transition::current_policy`] names it.
    /// Whether it is in force is not checked.
    pub fn policy(&self) -> Result<Option<Policy>, Error> {
        read_policy_of_cur(&self.tx)
    }

    /// Make the transition durable (synchronous=FULL: after the WAL is synced).
    /// A transition with a failed step is refused with [`Error::Poisoned`]
    /// and rolled back.
    pub fn commit(self) -> Result<(), Error> {
        if self.poisoned {
            return Err(Error::Poisoned);
        }
        self.tx.commit().map_err(Error::from)
    }

    /// Run one step; after a failed step the transition cannot be committed.
    pub(crate) fn step<R>(
        &mut self,
        f: impl FnOnce(&Transaction<'_>, Time) -> Result<R, Error>,
    ) -> Result<R, Error> {
        if self.poisoned {
            return Err(Error::Poisoned);
        }
        let r = f(&self.tx, self.t);
        self.poisoned = r.is_err();
        r
    }
}

/// Moments are stored as signed SQLite integers; t ≥ 2^63 is refused.
pub(crate) fn time_to_sql(t: Time) -> Result<i64, Error> {
    i64::try_from(t.0).map_err(|_| Error::OutOfRange)
}

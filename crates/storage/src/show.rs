// SPDX-License-Identifier: MPL-2.0
//! The display of a source (docs/specs/quote-path.md «Показ»): the only way to record the
//! decisions and the executions of the PEP for it.

use idris_core::{Digest, Op, RevId, Time};
use idris_evidence_core::PolicyDecision;

use crate::snapshot::policy_in_force;
use crate::{Error, Shown, Store, Transition};

/// What is to be displayed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Display<T> {
    /// The text or a page of a source.
    Source {
        content: T,
        /// The revision that all of `content` is of.
        rev: RevId,
        part: Part,
        /// A moment after that of the transition from which on `content` must not be seen, if
        /// something besides the decisions sets one.
        limit: Option<Time>,
    },
    /// A refusal of the gate, without a text of a source. `whole`: the whole unit is withheld.
    Refusal { content: T, whole: bool },
}

/// What of the revision is displayed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Part {
    /// A portion of the found fragments; none, if nothing is found. Cur decides about that
    /// too: otherwise a text that may not be shown would answer that nothing is found in it.
    Fragments(Vec<Stretch>),
    /// The quote of the request `rqid` in the unit with the address `unit`.
    Quote { rqid: Digest, unit: Digest },
    /// A page by its number in the PDF, counted from 0 as in an Anchor.
    Page(u64),
}

/// `len` scalars of a revision from `aoff`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stretch {
    pub aoff: u64,
    pub len: u64,
}

/// The answer to [`Store::show`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Displayed {
    Sent,
    /// Cur does not allow the display, the outcome says why. Only the decisions are recorded.
    Refused(PolicyDecision),
}

impl Store {
    /// Display what `read` gives: record the decisions about it and its executions, and only
    /// then, after COMMIT, give the content to `send` with the moment from which on it must
    /// not be seen, if there is one. Until `send` returns no new Π can be published.
    ///
    /// `read` has the moment and the database of the transition. If it fails, for example
    /// because the display was closed, nothing is written, not even the watermark. The same
    /// holds for every error of the store, [`Error::NotFresh`] if Cur is not in force among
    /// them, and `send` is not called.
    ///
    /// About a source Cur decides in the context of the user of this device: offline with
    /// what is displayed and storage of the revision, then index of the revision for the
    /// fragments, or cache of the unit for a quote that is saved for its request. Every
    /// decision is recorded, also after a refusal. If all are Allow, the content is sent until
    /// the first end of these rights or `limit`; otherwise it is dropped, and the answer is the
    /// first other outcome in this order.
    ///
    /// A refusal of the gate has no text of a source: nothing is decided or recorded about it,
    /// and it has no end. But it needs a Cur in force, unless the whole unit is withheld.
    ///
    /// It is for the caller that the content is of this revision and this part of it, that
    /// `read` refuses if the revision or the request is not stored any more, that V4 has passed
    /// a unit, and that the content goes nowhere else.
    pub fn show<T, E: From<Error>>(
        &mut self,
        clock: impl FnOnce() -> Time,
        read: impl FnOnce(&Transition<'_>) -> Result<Display<T>, E>,
        send: impl FnOnce(T, Option<Time>),
    ) -> Result<Displayed, E> {
        let mut tr = self.begin(clock)?;
        let (content, until) = match read(&tr)? {
            Display::Source {
                content,
                rev,
                part,
                limit,
            } => match tr.permit(rev, part)? {
                Ok(leases) => (content, leases.into_iter().chain(limit).min()),
                Err(outcome) => {
                    tr.commit()?;
                    return Ok(Displayed::Refused(outcome));
                }
            },
            Display::Refusal { content, whole } => {
                if !whole {
                    policy_in_force(&tr.tx, tr.time())?;
                }
                (content, None)
            }
        };
        tr.commit()?;
        send(content, until);
        Ok(Displayed::Sent)
    }
}

impl Transition<'_> {
    /// Decide about every operation of a display of `part` of `rev`, and if Cur allows them
    /// all, record their executions. The leases of the decisions, or the first refusal.
    fn permit(
        &mut self,
        rev: RevId,
        part: Part,
    ) -> Result<Result<Vec<Time>, PolicyDecision>, Error> {
        let ctx = self.context()?;
        let mut decided = vec![];
        for (op, shown) in self.operations(part)? {
            decided.push((self.decide(op, &ctx, rev)?, shown));
        }
        let mut outcomes = decided.iter().map(|((_, d), _)| d.outcome);
        if let Some(refused) = outcomes.find(|o| *o != PolicyDecision::Allow) {
            return Ok(Err(refused));
        }
        for (decision, shown) in &decided {
            for shown in shown {
                self.execute_allowed(decision, *shown)?;
            }
        }
        Ok(Ok(decided.iter().map(|((_, d), _)| d.lease).collect()))
    }

    /// The operations of a display of `part` in the order that [`Store::show`] names, each
    /// with what is executed of it.
    fn operations(&self, part: Part) -> Result<Vec<(Op, Vec<Shown>)>, Error> {
        let storage = (Op::Storage, vec![Shown::Object]);
        Ok(match part {
            Part::Fragments(stretches) => {
                let ranges = stretches
                    .iter()
                    .map(|&Stretch { aoff: off, len }| Shown::Range { off, len });
                vec![
                    (Op::Offline, ranges.collect()),
                    storage,
                    (Op::Index, vec![Shown::Object]),
                ]
            }
            Part::Quote { rqid, unit } => {
                let shown = vec![Shown::Unit(unit)];
                let mut operations = vec![(Op::Offline, shown.clone()), storage];
                if self.stored_unit(rqid)?.is_some_and(|u| u.address == unit) {
                    operations.push((Op::Cache, shown));
                }
                operations
            }
            Part::Page(page) => vec![(Op::Offline, vec![Shown::Page(page)]), storage],
        })
    }
}

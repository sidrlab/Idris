// SPDX-License-Identifier: MPL-2.0
//! The request of a place of a text (docs/specs/quote-path.md «Запрос и Entry»).

use idris_codec::{Origin, OriginKind, OriginMethod, write_origin};
use idris_core::{Digest, EvId, Lang, Op, OriginId, RevId, Time};
use idris_evidence_core::PolicyDecision;
use rusqlite::{OptionalExtension, params};

use crate::audit::int;
use crate::content::read_text_revision;
use crate::entry::{cut, insert_entry, read_entry_of};
use crate::provenance::{CORE_VERSION, insert_provenance};
use crate::{
    Error, Execution, Method, ObjectKind, Provenance, Shown, Store, Transition, digest_from_sql,
};

/// A place of a text: `len` scalars of `rev` from `aoff`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Passage {
    pub rev: RevId,
    pub aoff: u64,
    pub len: u64,
}

/// The answer to [`Store::request`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Requested {
    /// The number of the stored request and the Entry of its place.
    Stored { rqid: Digest, ev: EvId },
    /// The revision is not stored: the cleanup has deleted it, or it never was.
    Missing,
    /// The place is empty, ends after the text, cuts a grapheme or is beyond the limits of an
    /// Entry.
    BadPlace,
    /// Cur does not allow to acquire the place, the outcome says why. Only the decision is
    /// recorded.
    Refused(PolicyDecision),
}

impl Store {
    /// The stored request of `place` with these `fb` and `loc`, or a new one with the number
    /// `rqid`, 32 random bytes. `fb`: whether the quote may come without its page.
    ///
    /// A new request takes the Entry of the place, if there is one. Only without it Cur
    /// decides about acquisition, in the context of the user of this device: with Allow the
    /// Entry is cut out of the text and stored with its Provenance.
    ///
    /// The first of these that does not hold is the answer, and then nothing is written, not
    /// even the watermark: the revision is stored, the place can be quoted, Cur is in force
    /// ([`Error::NotFresh`]). [`Error::Corrupt`] if the stored Entry is not the one of its
    /// place.
    pub fn request(
        &mut self,
        clock: impl FnOnce() -> Time,
        place: &Passage,
        fb: bool,
        loc: Lang,
        rqid: Digest,
    ) -> Result<Requested, Error> {
        let mut tr = self.begin(clock)?;
        let stored = tr.step(|tx, _| read_entry_of(tx, place))?;
        let ev = match stored {
            Some(entry) => entry.id,
            None => match tr.acquire(place)? {
                Ok(ev) => ev,
                Err(refusal) => {
                    if let Requested::Refused(_) = refusal {
                        tr.commit()?;
                    }
                    return Ok(refusal);
                }
            },
        };
        let rqid = tr.request_of(place, fb, loc, rqid)?;
        tr.commit()?;
        Ok(Requested::Stored { rqid, ev })
    }
}

impl Transition<'_> {
    /// Cut and store the Entry of `place`, which has none, or say why not.
    fn acquire(&mut self, place: &Passage) -> Result<Result<EvId, Requested>, Error> {
        let Some(revision) = self.step(|tx, _| read_text_revision(tx, place.rev))? else {
            return Ok(Err(Requested::Missing));
        };
        let text: Vec<char> = revision.text.chars().collect();
        let Some(entry) = cut(&text, revision.obj, place) else {
            return Ok(Err(Requested::BadPlace));
        };
        let ctx = self.context()?;
        let (decision, d) = self.decide(Op::Acquisition, &ctx, place.rev)?;
        if d.outcome != PolicyDecision::Allow {
            return Ok(Err(Requested::Refused(d.outcome)));
        }
        let run = self.execute(&Execution {
            decision,
            ctx: d.ctx,
            op: d.op,
            obj: d.obj,
            ppid: d.ppid,
            shown: Shown::Range {
                off: place.aoff,
                len: place.len,
            },
        })?;
        self.step(|tx, t| {
            let origin = Origin {
                kind: OriginKind::Entry,
                method: OriginMethod::Acquisition {
                    run,
                    core: CORE_VERSION.chars().collect(),
                    t,
                },
                source: place.rev.0,
            };
            let ev = insert_entry(tx, entry, OriginId(write_origin(&origin).address))?;
            let provenance = Provenance {
                obj: ev.0,
                kind: ObjectKind::Entry,
                method: Method::Acquisition,
                source: place.rev.0,
            };
            insert_provenance(tx, t, &provenance)?;
            Ok(Ok(ev))
        })
    }

    /// The number of the stored request, or `rqid`, under which it is stored now. The place
    /// has an Entry.
    fn request_of(
        &mut self,
        place: &Passage,
        fb: bool,
        loc: Lang,
        rqid: Digest,
    ) -> Result<Digest, Error> {
        self.step(|tx, _| {
            let rev = &place.rev.0.0[..];
            let (aoff, len) = (int(place.aoff)?, int(place.len)?);
            let loc = &loc.0.to_be_bytes()[..];
            let stored: Option<Vec<u8>> = tx
                .query_row(
                    "SELECT rqid FROM quote_request \
                     WHERE rev = ?1 AND aoff = ?2 AND len = ?3 AND fb = ?4 AND loc = ?5",
                    params![rev, aoff, len, fb, loc],
                    |r| r.get(0),
                )
                .optional()?;
            if let Some(stored) = stored {
                return digest_from_sql(&stored);
            }
            tx.execute(
                "INSERT INTO quote_request (rqid, rev, aoff, len, fb, loc) \
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
                params![&rqid.0[..], rev, aoff, len, fb, loc],
            )?;
            Ok(rqid)
        })
    }
}

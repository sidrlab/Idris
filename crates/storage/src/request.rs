// SPDX-License-Identifier: MPL-2.0
//! The request of a place of a text (docs/specs/quote-path.md «Запрос и Entry»).

use idris_codec::{Origin, OriginKind, OriginMethod, write_origin};
use idris_core::{Digest, EvId, Lang, ObjId, Op, OriginId, RevId, Time};
use idris_evidence_core::PolicyDecision;
use rusqlite::{Connection, OptionalExtension, Row, params};

use crate::audit::{int, uint};
use crate::content::read_text_revision;
use crate::entry::{cut, insert_entry, read_entry_of};
use crate::provenance::{CORE_VERSION, insert_provenance};
use crate::{Error, Method, ObjectKind, Provenance, Shown, Store, Transition, digest_from_sql};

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
    /// The number of the stored request, the Entry of its place and the ObjId of its revision.
    Stored { rqid: Digest, ev: EvId, obj: ObjId },
    /// The revision is not stored: the cleanup has deleted it, or it never was.
    Missing,
    /// The place is empty, ends after the text, cuts a grapheme or is beyond the limits of an
    /// Entry.
    BadPlace,
    /// Cur does not allow to acquire the place, the outcome says why. Only the decision is
    /// recorded.
    Refused(PolicyDecision),
}

/// A stored request, read by its number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoredRequest {
    pub place: Passage,
    /// Whether the quote may come without its page.
    pub fb: bool,
    pub loc: Lang,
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
        let (ev, obj) = match stored {
            Some(entry) => (entry.id, entry.obj),
            None => match tr.acquire(place)? {
                Ok(acquired) => acquired,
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
        Ok(Requested::Stored { rqid, ev, obj })
    }
}

impl Transition<'_> {
    /// The request with the number `rqid`; `None` if there is none, or the cleanup or a new
    /// key has deleted it.
    pub fn stored_request(&self, rqid: Digest) -> Result<Option<StoredRequest>, Error> {
        read_request(&self.tx, rqid)
    }

    /// Cut and store the Entry of `place`, which has none, or say why not. With the address of
    /// the Entry comes the ObjId of the revision.
    fn acquire(&mut self, place: &Passage) -> Result<Result<(EvId, ObjId), Requested>, Error> {
        let Some(revision) = self.step(|tx, _| read_text_revision(tx, place.rev))? else {
            return Ok(Err(Requested::Missing));
        };
        let text: Vec<char> = revision.text.chars().collect();
        let Some(entry) = cut(&text, revision.obj, place) else {
            return Ok(Err(Requested::BadPlace));
        };
        let ctx = self.context()?;
        let decision = self.decide(Op::Acquisition, &ctx, place.rev)?;
        if decision.1.outcome != PolicyDecision::Allow {
            return Ok(Err(Requested::Refused(decision.1.outcome)));
        }
        let shown = Shown::Range {
            off: place.aoff,
            len: place.len,
        };
        let run = self.execute_allowed(&decision, shown)?;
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
            Ok(Ok((ev, revision.obj)))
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

pub(crate) fn read_request(
    conn: &Connection,
    rqid: Digest,
) -> Result<Option<StoredRequest>, Error> {
    conn.query_row(
        "SELECT rev, aoff, len, fb, loc FROM quote_request WHERE rqid = ?1",
        [&rqid.0[..]],
        |r| Ok(request_of_row(r)),
    )
    .optional()?
    .transpose()
}

fn request_of_row(r: &Row<'_>) -> Result<StoredRequest, Error> {
    Ok(StoredRequest {
        place: Passage {
            rev: RevId(digest_from_sql(&r.get::<_, Vec<u8>>(0)?)?),
            aoff: uint(r.get(1)?)?,
            len: uint(r.get(2)?)?,
        },
        fb: r.get(3)?,
        loc: Lang(u64::from_be_bytes(r.get(4)?)),
    })
}

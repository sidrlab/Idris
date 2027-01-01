// SPDX-License-Identifier: MPL-2.0
//! What a release is computed from (docs/specs/signer.md «Выпуск», step 1).

use idris_codec::{QuoteRequest, read_policy};
use idris_core::{Digest, FacId, Time};
use idris_evidence_core::{Anchor, Entry, PageRequest, Policy, RequestContext};
use rusqlite::{Connection, OptionalExtension};

use crate::content::read_anchors;
use crate::entry::read_entry_of;
use crate::release_key::{context_of, read_current_release_key};
use crate::request::read_request;
use crate::{
    Error, ReleaseKeyRecord, Store, StoredRequest, Transition, digest_from_sql, read_watermark,
};

/// The state of the store at the moment `t`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Snapshot {
    pub t: Time,
    /// Cur, read from its bytes; its `pid` is their address.
    pub policy: Option<Policy>,
    /// The current release key, as [`Store::current_release_key`] gives it.
    pub key: Option<ReleaseKeyRecord>,
    /// The request asked for; `None` if it is not stored.
    pub request: Option<RequestRecords>,
}

/// A stored request and the records that its quote is made of.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RequestRecords {
    pub request: StoredRequest,
    /// The Entry of its place.
    pub entry: Entry,
    /// The Anchors of its revision, as [`Store::anchors`] gives them.
    pub anchors: Vec<Anchor>,
}

impl RequestRecords {
    /// ReqAPI of this request, whose number is `rqid`, from the user of `key`
    /// (docs/specs/signer.md «Типы и байты»): the page asked for is of the PDF of the revision.
    /// The unit is released for it, and V4 compares the unit with it.
    pub fn quote_request(&self, rqid: Digest, key: &ReleaseKeyRecord) -> QuoteRequest {
        let StoredRequest { place, fb, loc } = self.request;
        let user = context_of(Some(key));
        QuoteRequest {
            rqid,
            c: RequestContext {
                subj: user.subj,
                ter: user.ter,
                pur: user.pur,
                loc,
                sel: Some(place.rev),
            },
            rev: place.rev,
            aoff: place.aoff,
            len: place.len,
            preq: Some(PageRequest {
                fac: FacId(self.entry.obj.0),
                fallback: fb,
            }),
        }
    }
}

impl Transition<'_> {
    /// The stored request `rqid` with its records, as [`Store::snapshot`] gives them.
    pub fn request_records(&self, rqid: Digest) -> Result<Option<RequestRecords>, Error> {
        read_request_records(&self.tx, rqid)
    }
}

impl Store {
    /// The snapshot at the moment that `clock` gives, with the request `rqid`, in one read
    /// transaction. It is not a transition: the watermark stays where it is, but a moment
    /// before it is refused with [`Error::ClockBehindWatermark`]. [`Error::Corrupt`] if the
    /// bytes of Cur are not the policy of its address, the Entry of the place of the request is
    /// missing or is another one, or as in [`Store::current_release_key`] and [`Store::anchors`].
    pub fn snapshot(
        &mut self,
        clock: impl FnOnce() -> Time,
        rqid: Digest,
    ) -> Result<Snapshot, Error> {
        let tx = self.conn.transaction()?;
        let t = clock();
        if read_watermark(&tx)?.is_some_and(|w| t < w) {
            return Err(Error::ClockBehindWatermark);
        }
        Ok(Snapshot {
            t,
            policy: read_policy_of_cur(&tx)?,
            key: read_current_release_key(&tx)?,
            request: read_request_records(&tx, rqid)?,
        })
    }
}

fn read_request_records(conn: &Connection, rqid: Digest) -> Result<Option<RequestRecords>, Error> {
    let Some(request) = read_request(conn, rqid)? else {
        return Ok(None);
    };
    Ok(Some(RequestRecords {
        request,
        entry: read_entry_of(conn, &request.place)?.ok_or(Error::Corrupt("request"))?,
        anchors: read_anchors(conn, request.place.rev)?,
    }))
}

/// Cur, if it is Fresh(Π, t): t ∈ [iss, iss + Δ), A1-r5 Def. 5.1. [`Error::NoPolicy`] if there
/// is none, [`Error::NotFresh`] if it has ended or has not begun.
pub(crate) fn policy_in_force(conn: &Connection, t: Time) -> Result<Policy, Error> {
    let pi = read_policy_of_cur(conn)?.ok_or(Error::NoPolicy)?;
    if t.0.checked_sub(pi.iss.0).is_none_or(|age| age >= pi.delta) {
        return Err(Error::NotFresh);
    }
    Ok(pi)
}

/// Cur, read from its bytes. [`Error::Corrupt`] if they are not the policy of its address.
pub(crate) fn read_policy_of_cur(conn: &Connection) -> Result<Option<Policy>, Error> {
    let row: Option<(Vec<u8>, Vec<u8>)> = conn
        .query_row(
            "SELECT r.pid, r.body FROM current_policy c \
             JOIN policy_revision r ON r.pid = c.pid",
            [],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()?;
    row.map(|(pid, body)| {
        let pid = digest_from_sql(&pid)?;
        read_policy(&body)
            .filter(|pi| pi.pid.0 == pid)
            .ok_or(Error::Corrupt("policy"))
    })
    .transpose()
}

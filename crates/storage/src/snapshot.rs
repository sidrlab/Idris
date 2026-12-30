// SPDX-License-Identifier: MPL-2.0
//! What a release is computed from (docs/specs/signer.md «Выпуск», step 1).

use idris_codec::read_policy;
use idris_core::{RevId, Time};
use idris_evidence_core::{Anchor, Policy};
use rusqlite::{Connection, OptionalExtension};

use crate::content::read_anchors;
use crate::release_key::read_current_release_key;
use crate::{Error, ReleaseKeyRecord, Store, digest_from_sql, read_watermark};

/// The state of the store at the moment `t`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Snapshot {
    pub t: Time,
    /// Cur, read from its bytes; its `pid` is their address.
    pub policy: Option<Policy>,
    /// The current release key, as [`Store::current_release_key`] gives it.
    pub key: Option<ReleaseKeyRecord>,
    /// The Anchors of the revision asked for, as [`Store::anchors`] gives them.
    pub anchors: Vec<Anchor>,
}

impl Store {
    /// The snapshot at the moment that `clock` gives, with the Anchors of `rev`, in one read
    /// transaction. It is not a transition: the watermark stays where it is, but a moment
    /// before it is refused with [`Error::ClockBehindWatermark`]. [`Error::Corrupt`] if the
    /// bytes of Cur are not the policy of its address, or as in
    /// [`Store::current_release_key`] and [`Store::anchors`].
    pub fn snapshot(
        &mut self,
        clock: impl FnOnce() -> Time,
        rev: RevId,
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
            anchors: read_anchors(&tx, rev)?,
        })
    }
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

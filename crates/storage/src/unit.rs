// SPDX-License-Identifier: MPL-2.0
//! The saved units of the requests (docs/specs/quote-path.md «Цитата», «Хранение»). The store
//! does not look into a unit: it is shown only after V4.

use idris_codec::object_address;
use idris_core::{Digest, Op, RevId, Time};
use idris_evidence_core::PolicyDecision;
use rusqlite::{Connection, OptionalExtension, params};

use crate::{Error, Shown, Store, Transition, digest_from_sql};

/// A signed unit to be saved: the bytes of its object, their signature and the bytes of the
/// object of its manifest M.
#[derive(Clone, Copy)]
pub struct NewUnit<'a> {
    pub su: &'a [u8],
    pub signature: &'a [u8; 64],
    pub manifest: &'a [u8],
}

/// A saved unit. The bytes have the text of the source, and only what V4 gives of them is to
/// be shown.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StoredUnit {
    /// The address of `su`.
    pub address: Digest,
    pub su: Vec<u8>,
    pub signature: [u8; 64],
}

impl Store {
    /// Save `unit` for the request `rqid`, in the place of the unit that it has, if Cur allows
    /// cache of the revision of the request in the context of the user of this device.
    ///
    /// The answer is that of Cur, and only Allow saves; another one is recorded, and the
    /// former unit stays. `None`, and nothing is written, if there is no such request: the
    /// cleanup or a new key has deleted it. Nothing is written either if Cur is not in force,
    /// [`Error::NotFresh`].
    ///
    /// It is for the caller that the unit answers this request and has a quote, that the
    /// signature is of its bytes, and that the manifest is the one that the unit names.
    pub fn save_unit(
        &mut self,
        clock: impl FnOnce() -> Time,
        rqid: Digest,
        unit: &NewUnit<'_>,
    ) -> Result<Option<PolicyDecision>, Error> {
        let mut tr = self.begin(clock)?;
        let Some(request) = tr.stored_request(rqid)? else {
            return Ok(None);
        };
        let ctx = tr.context()?;
        let decision = tr.decide(Op::Cache, &ctx, request.place.rev)?;
        let outcome = decision.1.outcome;
        if outcome == PolicyDecision::Allow {
            let address = object_address(unit.su);
            tr.execute_allowed(&decision, Shown::Unit(address))?;
            tr.step(|tx, _| put_unit(tx, rqid, address, unit))?;
        }
        tr.commit()?;
        Ok(Some(outcome))
    }
}

impl Transition<'_> {
    /// The saved unit of the request `rqid`, if it has one. [`Error::Corrupt`] if the bytes are
    /// not those of its address.
    pub fn stored_unit(&self, rqid: Digest) -> Result<Option<StoredUnit>, Error> {
        let row: Option<(Vec<u8>, Vec<u8>, [u8; 64])> = self
            .tx
            .query_row(
                "SELECT unit, su, signature FROM release_unit WHERE rqid = ?1",
                [&rqid.0[..]],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()?;
        row.map(|(address, su, signature)| {
            let address = digest_from_sql(&address)?;
            if object_address(&su) != address {
                return Err(Error::Corrupt("unit"));
            }
            Ok(StoredUnit {
                address,
                su,
                signature,
            })
        })
        .transpose()
    }
}

fn put_unit(
    conn: &Connection,
    rqid: Digest,
    address: Digest,
    unit: &NewUnit<'_>,
) -> Result<(), Error> {
    conn.execute(
        "INSERT INTO release_unit (rqid, unit, su, signature, kid, manifest) \
         VALUES (?1, ?2, ?3, ?4, ?5, ?6) \
         ON CONFLICT (rqid) DO UPDATE SET unit = excluded.unit, su = excluded.su, \
         signature = excluded.signature, kid = excluded.kid, manifest = excluded.manifest",
        params![
            &rqid.0[..],
            &address.0[..],
            unit.su,
            &unit.signature[..],
            &object_address(unit.manifest).0[..],
            unit.manifest,
        ],
    )?;
    Ok(())
}

/// Whether a request of `rev` has a unit.
pub(crate) fn has_units(conn: &Connection, rev: RevId) -> Result<bool, Error> {
    let sql = "SELECT EXISTS (SELECT 1 FROM release_unit JOIN quote_request USING (rqid) \
               WHERE rev = ?1)";
    Ok(conn.query_row(sql, [&rev.0.0[..]], |r| r.get(0))?)
}

/// Delete the units of the requests of `rev`. The schema demands the record of a cleanup of
/// `rev` before that.
pub(crate) fn delete_units(conn: &Connection, rev: RevId) -> Result<(), Error> {
    conn.execute(
        "DELETE FROM release_unit \
         WHERE rqid IN (SELECT rqid FROM quote_request WHERE rev = ?1)",
        [&rev.0.0[..]],
    )?;
    Ok(())
}

// SPDX-License-Identifier: MPL-2.0
//! The public keys of the release (docs/specs/signer.md «Ключ»): only added, and the
//! last one is current. The seed never reaches the database.

use idris_codec::release_key_id;
use idris_core::{Context, Digest, PurpId, SubjId, TerrId};
use rusqlite::{Connection, OptionalExtension, params};

use crate::transition::time_to_sql;
use crate::{Error, Store, Transition, digest_from_sql};

/// A public key of the release and its address.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReleaseKeyRecord {
    pub key_id: Digest,
    /// The 32 bytes of RFC 8032.
    pub public: [u8; 32],
}

impl ReleaseKeyRecord {
    /// The subject of the context c under this key: the first 8 bytes of its key_id
    /// (docs/specs/signer.md «Типы и байты»).
    pub fn subject(&self) -> SubjId {
        let Digest([a, b, c, d, e, f, g, h, ..]) = self.key_id;
        SubjId(u64::from_be_bytes([a, b, c, d, e, f, g, h]))
    }
}

impl Transition<'_> {
    /// As [`Store::context`], in this transition.
    pub(crate) fn context(&self) -> Result<Context, Error> {
        read_context(&self.tx)
    }

    /// Add the public key `public`, which becomes the current one, and return its key_id. The
    /// stored requests and units are of the key before it, so they are deleted. Refused if the
    /// key was ever added before. That the bytes are a point of the curve is not checked here.
    pub fn add_release_key(&mut self, public: &[u8; 32]) -> Result<Digest, Error> {
        self.step(|tx, t| {
            let key_id = release_key_id(public);
            tx.execute(
                "INSERT INTO release_key (key_id, public, t) VALUES (?1, ?2, ?3)",
                params![&key_id.0[..], &public[..], time_to_sql(t)?],
            )?;
            for table in ["release_unit", "quote_request"] {
                tx.execute(&format!("DELETE FROM {table}"), [])?;
            }
            Ok(key_id)
        })
    }

    /// As [`Store::current_release_key`], in this transition: with a key added in it.
    pub fn current_release_key(&self) -> Result<Option<ReleaseKeyRecord>, Error> {
        read_current_release_key(&self.tx)
    }
}

impl Store {
    /// The last added key, if there is one. [`Error::Corrupt`] if its key_id is not the
    /// address of its bytes. That they are a point of the curve is for the caller to
    /// check.
    pub fn current_release_key(&self) -> Result<Option<ReleaseKeyRecord>, Error> {
        read_current_release_key(&self.conn)
    }

    /// The context c of the user of this device: the subject of the current key, 0 before the
    /// first one, and the purpose «personal».
    pub fn context(&self) -> Result<Context, Error> {
        read_context(&self.conn)
    }
}

fn read_context(conn: &Connection) -> Result<Context, Error> {
    Ok(context_of(read_current_release_key(conn)?.as_ref()))
}

/// The context c of the user whose current key is `key`.
pub(crate) fn context_of(key: Option<&ReleaseKeyRecord>) -> Context {
    Context {
        subj: key.map_or(SubjId(0), ReleaseKeyRecord::subject),
        ter: TerrId(0),
        pur: PurpId(0),
    }
}

pub(crate) fn read_current_release_key(
    conn: &Connection,
) -> Result<Option<ReleaseKeyRecord>, Error> {
    let row: Option<(Vec<u8>, Vec<u8>)> = conn
        .query_row(
            "SELECT key_id, public FROM release_key ORDER BY seq DESC LIMIT 1",
            [],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()?;
    row.map(|(key_id, public)| {
        let key_id = digest_from_sql(&key_id)?;
        let public = digest_from_sql(&public)?.0;
        if release_key_id(&public) != key_id {
            return Err(Error::Corrupt("key_id"));
        }
        Ok(ReleaseKeyRecord { key_id, public })
    })
    .transpose()
}

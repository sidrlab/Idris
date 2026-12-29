// SPDX-License-Identifier: MPL-2.0
//! The public keys of the release (docs/specs/signer.md «Ключ»): only added, and the
//! last one is current. The seed never reaches the database.

use idris_codec::release_key_id;
use idris_core::Digest;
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

impl Transition<'_> {
    /// Add the public key `public`, which becomes the current one, and return its
    /// key_id. Refused if the key was ever added before. That the bytes are a point of
    /// the curve is not checked here.
    pub fn add_release_key(&mut self, public: &[u8; 32]) -> Result<Digest, Error> {
        self.step(|tx, t| {
            let key_id = release_key_id(public);
            tx.execute(
                "INSERT INTO release_key (key_id, public, t) VALUES (?1, ?2, ?3)",
                params![&key_id.0[..], &public[..], time_to_sql(t)?],
            )?;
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

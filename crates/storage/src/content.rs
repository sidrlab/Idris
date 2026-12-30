// SPDX-License-Identifier: MPL-2.0
//! What a book package leaves in the store (docs/specs/book-package.md): the text, its
//! PDF, the Anchors and the manifest. Every read counts the address of the bytes again (S2)
//! and gives [`Error::Corrupt`] when it is not the one asked for.
//!
//! That Cur lets a text be shown is not checked here. A release takes its Anchors from
//! [`Store::snapshot`], so that they are of one moment with Cur.

use idris_codec::{content_address, read_anchor, text_revision_address};
use idris_core::{Digest, FacId, ObjId, RevId};
use idris_evidence_core::{Anchor, AnchorStatus};
use rusqlite::{Connection, OptionalExtension, Row};

use crate::{Error, Store, digest_from_sql};

/// The number of the status in `anchor`: the only one that the schema takes.
pub(crate) const VERIFIED: i64 = 0;

/// The text of a revision and the PDF that it was taken from.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TextRevision {
    pub obj: ObjId,
    pub text: String,
}

impl Store {
    /// `None` if the revision was never stored or the cleanup has deleted it.
    pub fn text_revision(&self, rev: RevId) -> Result<Option<TextRevision>, Error> {
        read_text_revision(&self.conn, rev)
    }

    /// The bytes of the PDF; `None` as in [`Store::text_revision`].
    pub fn facsimile_revision(&self, fac: FacId) -> Result<Option<Vec<u8>>, Error> {
        read_facsimile(&self.conn, fac)
    }

    /// The Anchors of the revision, all of them verified, in the ascending order of their
    /// addresses. Those that Cur has revoked are among them, and they stay when the text is
    /// deleted.
    pub fn anchors(&self, rev: RevId) -> Result<Vec<Anchor>, Error> {
        read_anchors(&self.conn, rev)
    }

    /// The manifest of the package with this digest, the `source` in Provenance: its
    /// declared provenance and its record of rights. It stays when the text is deleted.
    pub fn package_manifest(&self, digest: Digest) -> Result<Option<Vec<u8>>, Error> {
        read_manifest(&self.conn, digest)
    }
}

pub(crate) fn read_text_revision(
    conn: &Connection,
    rev: RevId,
) -> Result<Option<TextRevision>, Error> {
    let row: Option<(Vec<u8>, Vec<u8>)> = conn
        .query_row(
            "SELECT obj, body FROM text_revision WHERE rev = ?1",
            [&rev.0.0[..]],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()?;
    row.map(|(obj, body)| {
        let obj = ObjId(digest_from_sql(&obj)?);
        String::from_utf8(body)
            .ok()
            .filter(|text| text_revision_address(obj, text) == rev)
            .map(|text| TextRevision { obj, text })
            .ok_or(Error::Corrupt("text revision"))
    })
    .transpose()
}

pub(crate) fn read_facsimile(conn: &Connection, fac: FacId) -> Result<Option<Vec<u8>>, Error> {
    let sql = "SELECT body FROM facsimile_revision WHERE fac = ?1";
    read_file(conn, sql, fac.0, "facsimile revision")
}

pub(crate) fn read_manifest(conn: &Connection, digest: Digest) -> Result<Option<Vec<u8>>, Error> {
    let sql = "SELECT body FROM package_manifest WHERE digest = ?1";
    read_file(conn, sql, digest, "package manifest")
}

/// The bytes that `sql` finds by their [`content_address`].
fn read_file(
    conn: &Connection,
    sql: &str,
    address: Digest,
    what: &'static str,
) -> Result<Option<Vec<u8>>, Error> {
    let body: Option<Vec<u8>> = conn
        .query_row(sql, [&address.0[..]], |r| r.get(0))
        .optional()?;
    if body
        .as_ref()
        .is_some_and(|body| content_address(body) != address)
    {
        return Err(Error::Corrupt(what));
    }
    Ok(body)
}

pub(crate) fn read_anchors(conn: &Connection, rev: RevId) -> Result<Vec<Anchor>, Error> {
    anchors_where(conn, "rev", rev.0)
}

/// Whether the Anchor with the address `aid` is stored, whole.
pub(crate) fn has_anchor(conn: &Connection, aid: Digest) -> Result<bool, Error> {
    Ok(!anchors_where(conn, "aid", aid)?.is_empty())
}

/// The Anchors with `value` in `column`, in the ascending order of their addresses.
fn anchors_where(conn: &Connection, column: &str, value: Digest) -> Result<Vec<Anchor>, Error> {
    let mut st = conn.prepare(&format!(
        "SELECT aid, rev, fac, st, body FROM anchor WHERE {column} = ?1 ORDER BY aid"
    ))?;
    let rows = st.query_map([&value.0[..]], |r| Ok(anchor_of_row(r)))?;
    rows.map(|r| r?).collect()
}

/// The Anchor of the bytes, if every column says the same as they do.
fn anchor_of_row(r: &Row<'_>) -> Result<Anchor, Error> {
    let row: [Vec<u8>; 3] = [r.get(0)?, r.get(1)?, r.get(2)?];
    let st: i64 = r.get(3)?;
    let body: Vec<u8> = r.get(4)?;
    read_anchor(&body)
        .filter(|a| {
            row == [a.aid.0.0, a.rev.0.0, a.fac.0.0]
                && st == VERIFIED
                && a.st == AnchorStatus::Verified
        })
        .ok_or(Error::Corrupt("anchor"))
}

// SPDX-License-Identifier: MPL-2.0
//! Provenance of objects (ADR-0015, GLOSSARY, I11): from what, by which
//! operation of the core and which build an object was obtained. The core
//! records what it observed; the provenance declared by a book package is in
//! its manifest, [`Store::package_manifest`], and is not interpreted here.

use idris_core::{Digest, Time};
use rusqlite::{Connection, OptionalExtension, params};

use crate::transition::time_to_sql;
use crate::{Error, Store, Transition, digest_from_sql, time_from_sql};

/// Version of the core build that observed the provenance.
const CORE_VERSION: &str = env!("CARGO_PKG_VERSION");

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjectKind {
    TextRevision,
    FacsimileRevision,
    Anchor,
    Entry,
}

/// The operation of the core that produced the object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Method {
    PackageImport,
    Acquisition,
}

const KINDS: [ObjectKind; 4] = [
    ObjectKind::TextRevision,
    ObjectKind::FacsimileRevision,
    ObjectKind::Anchor,
    ObjectKind::Entry,
];
const METHODS: [Method; 2] = [Method::PackageImport, Method::Acquisition];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Provenance {
    pub obj: Digest,
    pub kind: ObjectKind,
    pub method: Method,
    /// Digest of the book package or of the object it was derived from.
    pub source: Digest,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ProvenanceRecord {
    pub provenance: Provenance,
    pub core_version: String,
    pub t: Time,
}

fn code<T: PartialEq>(all: &[T], v: &T) -> i64 {
    all.iter().position(|x| x == v).unwrap() as i64 + 1
}

fn decode<T: Copy>(all: &[T], c: i64, what: &'static str) -> Result<T, Error> {
    usize::try_from(c - 1)
        .ok()
        .and_then(|i| all.get(i).copied())
        .ok_or(Error::Corrupt(what))
}

impl Transition<'_> {
    /// Record provenance. The same object, method and source again adds no
    /// record; with another kind it is [`Error::ProvenanceConflict`].
    pub fn record_provenance(&mut self, p: &Provenance) -> Result<(), Error> {
        self.step(|tx, t| {
            if !has_provenance(tx, p)? {
                insert_provenance(tx, t, p)?;
            }
            Ok(())
        })
    }
}

/// Whether `p` is recorded. [`Error::ProvenanceConflict`] if it is with another kind.
pub(crate) fn has_provenance(conn: &Connection, p: &Provenance) -> Result<bool, Error> {
    let kind: Option<i64> = conn
        .query_row(
            "SELECT kind FROM provenance WHERE obj = ?1 AND method = ?2 AND source = ?3",
            params![&p.obj.0[..], code(&METHODS, &p.method), &p.source.0[..]],
            |r| r.get(0),
        )
        .optional()?;
    match kind {
        Some(kind) if kind != code(&KINDS, &p.kind) => Err(Error::ProvenanceConflict),
        kind => Ok(kind.is_some()),
    }
}

/// The column `declared` stays empty: the manifest is stored once, not with each object.
pub(crate) fn insert_provenance(conn: &Connection, t: Time, p: &Provenance) -> Result<(), Error> {
    conn.execute(
        "INSERT INTO provenance (obj, kind, method, source, core_version, t) \
         VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
        params![
            &p.obj.0[..],
            code(&KINDS, &p.kind),
            code(&METHODS, &p.method),
            &p.source.0[..],
            CORE_VERSION,
            time_to_sql(t)?,
        ],
    )?;
    Ok(())
}

impl Store {
    /// Provenance records of an object, in the order they were made.
    pub fn provenance(&self, obj: Digest) -> Result<Vec<ProvenanceRecord>, Error> {
        let mut st = self.conn.prepare(
            "SELECT kind, method, source, core_version, t FROM provenance \
             WHERE obj = ?1 ORDER BY seq",
        )?;
        let rows = st.query_map([&obj.0[..]], |r| {
            Ok((
                r.get::<_, i64>(0)?,
                r.get::<_, i64>(1)?,
                r.get::<_, Vec<u8>>(2)?,
                r.get::<_, String>(3)?,
                r.get::<_, i64>(4)?,
            ))
        })?;
        rows.map(|row| {
            let (kind, method, source, core_version, t) = row?;
            Ok(ProvenanceRecord {
                provenance: Provenance {
                    obj,
                    kind: decode(&KINDS, kind, "object kind")?,
                    method: decode(&METHODS, method, "provenance method")?,
                    source: digest_from_sql(&source)?,
                },
                core_version,
                t: time_from_sql(t)?,
            })
        })
        .collect()
    }
}

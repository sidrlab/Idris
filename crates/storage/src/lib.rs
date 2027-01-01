// SPDX-License-Identifier: MPL-2.0
//! Idris storage: the core database, SQLite through `rusqlite`, with the
//! append-only AuditLog in the same file (DECISION §42, ADR-0015).
//!
//! Only the core opens the database: the file is locked exclusively while a
//! [`Store`] is open, and every accepted transition is one
//! [`Transition`]: a `BEGIN IMMEDIATE` transaction whose first step is the
//! watermark of S11 (A1-r5 §16.2). The schema itself refuses edits of
//! append-only records and backward moves of Cur and the watermark.

mod audit;
mod cleanup;
mod content;
mod entry;
mod error;
mod import;
mod migrate;
mod policy;
mod provenance;
mod release_key;
mod request;
mod show;
mod snapshot;
mod transition;
mod unit;

use std::path::Path;
use std::time::Duration;

use idris_core::{PolicyId, Time};
use rusqlite::{Connection, OptionalExtension};

pub use audit::{
    AuditEvent, AuditRecord, Cleanup, Decision, DecisionId, Execution, Release, Shown,
};
pub use cleanup::Cleaned;
pub use content::TextRevision;
pub use error::Error;
pub use import::Import;
pub use migrate::LATEST_SCHEMA;
pub use provenance::{Method, ObjectKind, Provenance, ProvenanceRecord};
pub use release_key::ReleaseKeyRecord;
pub use request::{Passage, Requested, StoredRequest};
pub use show::{Display, Displayed, Part, Stretch};
pub use snapshot::{RequestRecords, Snapshot};
pub use transition::Transition;
pub use unit::{NewUnit, StoredUnit};

/// The current policy revision Cur, as the store indexes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PolicyHead {
    pub pid: PolicyId,
    pub iss: Time,
    /// Π.Δ in ticks.
    pub delta: u64,
}

/// The open core database. One per process; a second open of the same file,
/// from this or another process, fails with [`Error::Busy`].
pub struct Store {
    conn: Connection,
}

impl Store {
    /// Open or create the database at `path` and bring it to
    /// [`LATEST_SCHEMA`].
    pub fn open(path: &Path) -> Result<Store, Error> {
        Store::open_with(path, migrate::MIGRATIONS)
    }

    fn open_with(path: &Path, migrations: &[&str]) -> Result<Store, Error> {
        let mut conn = Connection::open(path)?;
        conn.busy_timeout(Duration::ZERO)?;
        // ADR-0015: EXCLUSIVE before the first access, so the file stays
        // locked while this connection is open and WAL makes no -shm file.
        let mode: String =
            conn.pragma_update_and_check(None, "locking_mode", "EXCLUSIVE", |r| r.get(0))?;
        if !mode.eq_ignore_ascii_case("exclusive") {
            return Err(Error::Pragma("locking_mode"));
        }
        // Recognise the file before writing anything to it.
        let found = migrate::identify(&mut conn, migrate::schema_after(migrations))?;
        let journal: String =
            conn.pragma_update_and_check(None, "journal_mode", "WAL", |r| r.get(0))?;
        if !journal.eq_ignore_ascii_case("wal") {
            return Err(Error::Pragma("journal_mode"));
        }
        conn.pragma_update(None, "synchronous", "FULL")?;
        conn.pragma_update(None, "foreign_keys", "ON")?;
        // REPLACE deletes fire DELETE triggers (they refuse) as well.
        conn.pragma_update(None, "recursive_triggers", "ON")?;
        // Deleted content is overwritten in the file (not in WAL frames).
        conn.pragma_update(None, "secure_delete", "ON")?;
        // Until a deletion ends SQLite keeps the old pages for its rollback, and by default,
        // from 64 KiB on, in a temporary file outside the database, which nothing wipes.
        conn.pragma_update(None, "temp_store", "MEMORY")?;
        migrate::apply(&mut conn, migrations, found)?;
        Ok(Store { conn })
    }

    /// The schema number of the open database (`PRAGMA user_version`).
    pub fn schema_version(&self) -> Result<u32, Error> {
        migrate::user_version(&self.conn)
    }

    /// The watermark W of S11, if a transition was ever accepted.
    pub fn watermark(&self) -> Result<Option<Time>, Error> {
        read_watermark(&self.conn)
    }

    /// Cur, if a revision of Π was ever published.
    pub fn current_policy(&self) -> Result<Option<PolicyHead>, Error> {
        read_current_policy(&self.conn)
    }
}

fn read_watermark(conn: &Connection) -> Result<Option<Time>, Error> {
    let t: Option<i64> = conn
        .query_row("SELECT t FROM watermark", [], |r| r.get(0))
        .optional()?;
    t.map(time_from_sql).transpose()
}

fn read_current_policy(conn: &Connection) -> Result<Option<PolicyHead>, Error> {
    let row: Option<(Vec<u8>, i64, i64)> = conn
        .query_row(
            "SELECT r.pid, r.iss, r.delta FROM current_policy c \
             JOIN policy_revision r ON r.pid = c.pid",
            [],
            |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
        )
        .optional()?;
    row.map(|(pid, iss, delta)| {
        Ok(PolicyHead {
            pid: PolicyId(digest_from_sql(&pid)?),
            iss: time_from_sql(iss)?,
            delta: u64::try_from(delta).map_err(|_| Error::Corrupt("delta"))?,
        })
    })
    .transpose()
}

fn time_from_sql(t: i64) -> Result<Time, Error> {
    u64::try_from(t)
        .map(Time)
        .map_err(|_| Error::Corrupt("time"))
}

fn digest_from_sql(b: &[u8]) -> Result<idris_core::Digest, Error> {
    <[u8; 32]>::try_from(b)
        .map(idris_core::Digest)
        .map_err(|_| Error::Corrupt("digest"))
}

#[cfg(test)]
mod tests;

// SPDX-License-Identifier: MPL-2.0
//! Migrations (ADR-0015 «Миграции»): SQL in this crate, applied in order on
//! open, each in one transaction together with its number in `user_version`.
//! Migrations add tables, columns, indexes and triggers; they never rewrite
//! the bytes or addresses of stored records.

use rusqlite::{Connection, TransactionBehavior};

use crate::Error;

/// `PRAGMA application_id` of the core database: ASCII "Idrs".
pub(crate) const APPLICATION_ID: i32 = 0x4964_7273;

pub(crate) const MIGRATIONS: &[&str] = &[
    include_str!("../migrations/0001_initial.sql"),
    include_str!("../migrations/0002_release.sql"),
    include_str!("../migrations/0003_content.sql"),
    include_str!("../migrations/0004_quote.sql"),
];

/// The schema number this build creates and understands.
pub const LATEST_SCHEMA: u32 = schema_after(MIGRATIONS);

/// The schema number of a new database after `migrations`.
#[expect(
    clippy::cast_possible_truncation,
    reason = "a few migrations, listed in the code; `try_from` is not a const fn"
)]
pub(crate) const fn schema_after(migrations: &[&str]) -> u32 {
    migrations.len() as u32
}

pub(crate) fn user_version(conn: &Connection) -> Result<u32, Error> {
    let v: i64 = conn.pragma_query_value(None, "user_version", |r| r.get(0))?;
    u32::try_from(v).map_err(|_| Error::Corrupt("user_version"))
}

/// Recognise the file: a new or empty database (schema 0) or a core
/// database of a schema this build knows. Reads only, so a foreign or newer
/// file is refused unchanged. Its IMMEDIATE transaction takes the lock of the
/// file at open, before anything else is read.
pub(crate) fn identify(conn: &mut Connection, known: u32) -> Result<u32, Error> {
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    let app: i32 = tx.pragma_query_value(None, "application_id", |r| r.get(0))?;
    let found = user_version(&tx)?;
    if app == 0 && found == 0 {
        let objects: i64 = tx.query_row("SELECT count(*) FROM sqlite_schema", [], |r| r.get(0))?;
        if objects != 0 {
            return Err(Error::ForeignDatabase);
        }
    } else if app != APPLICATION_ID {
        return Err(Error::ForeignDatabase);
    }
    if found > known {
        return Err(Error::SchemaTooNew { found, known });
    }
    tx.commit()?;
    Ok(found)
}

/// Apply the migrations after `found`, each in one transaction together with
/// its number.
pub(crate) fn apply(conn: &mut Connection, migrations: &[&str], found: u32) -> Result<(), Error> {
    for (number, sql) in (1u32..).zip(migrations).skip(found as usize) {
        let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
        tx.execute_batch(sql)?;
        if number == 1 {
            tx.pragma_update(None, "application_id", APPLICATION_ID)?;
        }
        tx.pragma_update(None, "user_version", number)?;
        tx.commit()?;
    }
    Ok(())
}

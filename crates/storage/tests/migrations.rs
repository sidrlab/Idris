// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «Миграции»: a new or empty database goes through every migration;
//! a newer or foreign database is not opened.

mod common;

use common::TempDir;
use idris_storage::{Error, LATEST_SCHEMA, Store};

#[test]
fn missing_file_is_migrated_to_the_latest_schema() {
    let dir = TempDir::new("missing");
    let store = Store::open(&dir.db()).unwrap();
    const { assert!(LATEST_SCHEMA >= 1) };
    assert_eq!(store.schema_version().unwrap(), LATEST_SCHEMA);
    assert_eq!(store.watermark().unwrap(), None);
    assert_eq!(store.current_policy().unwrap(), None);
}

#[test]
fn zero_length_file_is_migrated_to_the_latest_schema() {
    let dir = TempDir::new("zero");
    std::fs::write(dir.db(), b"").unwrap();
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.schema_version().unwrap(), LATEST_SCHEMA);
}

#[test]
fn reopening_changes_nothing() {
    let dir = TempDir::new("reopen");
    drop(Store::open(&dir.db()).unwrap());
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.schema_version().unwrap(), LATEST_SCHEMA);
}

#[test]
fn newer_database_is_not_opened() {
    let dir = TempDir::new("newer");
    drop(Store::open(&dir.db()).unwrap());
    {
        let conn = rusqlite::Connection::open(dir.db()).unwrap();
        conn.pragma_update(None, "user_version", LATEST_SCHEMA + 1)
            .unwrap();
    }
    match Store::open(&dir.db()) {
        Err(Error::SchemaTooNew { found, known }) => {
            assert_eq!((found, known), (LATEST_SCHEMA + 1, LATEST_SCHEMA));
        }
        other => panic!("expected SchemaTooNew, got {:?}", other.err()),
    }
}

#[test]
fn foreign_sqlite_file_is_not_opened() {
    let dir = TempDir::new("foreign");
    {
        let conn = rusqlite::Connection::open(dir.db()).unwrap();
        conn.execute_batch("CREATE TABLE notes (body TEXT);")
            .unwrap();
    }
    let before = std::fs::read(dir.db()).unwrap();
    assert!(matches!(
        Store::open(&dir.db()),
        Err(Error::ForeignDatabase)
    ));
    // Refused before anything is written: same bytes, still not in WAL.
    assert_eq!(std::fs::read(dir.db()).unwrap(), before);
    let conn = rusqlite::Connection::open(dir.db()).unwrap();
    let mode: String = conn
        .pragma_query_value(None, "journal_mode", |r| r.get(0))
        .unwrap();
    assert_eq!(mode, "delete");
}

#[test]
fn file_with_another_application_id_is_not_opened() {
    let dir = TempDir::new("appid");
    {
        let conn = rusqlite::Connection::open(dir.db()).unwrap();
        conn.pragma_update(None, "application_id", 0x1234_5678)
            .unwrap();
    }
    assert!(matches!(
        Store::open(&dir.db()),
        Err(Error::ForeignDatabase)
    ));
}

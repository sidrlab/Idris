// SPDX-License-Identifier: MPL-2.0
//! Tests that need the private connection: the schema as the second line of
//! defence (ADR-0015), probed with raw SQL that bypasses the typed API.

use std::path::PathBuf;

use idris_codec::Object;

use super::*;

const EPS: u64 = 1_000_000;

pub(crate) struct TempDir(PathBuf);

impl TempDir {
    pub(crate) fn new(name: &str) -> TempDir {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "idris-storage-unit-{}-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed),
            name
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        TempDir(dir)
    }

    pub(crate) fn db(&self) -> PathBuf {
        self.0.join("core.sqlite")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn table_exists(store: &Store, name: &str) -> bool {
    store
        .conn
        .query_row(
            "SELECT count(*) FROM sqlite_schema WHERE type = 'table' AND name = ?1",
            [name],
            |r| r.get::<_, i64>(0),
        )
        .unwrap()
        == 1
}

#[test]
fn failed_migration_leaves_no_partial_schema() {
    let dir = TempDir::new("failed-migration");
    let broken = [
        migrate::MIGRATIONS[0],
        "CREATE TABLE half (a INTEGER) STRICT; CREATE TABLE broken (;",
    ];
    assert!(Store::open_with(&dir.db(), &broken).is_err());
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.schema_version().unwrap(), 1);
    assert!(table_exists(&store, "watermark"));
    assert!(!table_exists(&store, "half"));
}

#[test]
fn schema_version_counts_the_applied_migrations() {
    let dir = TempDir::new("schema-version");
    let two = [
        migrate::MIGRATIONS[0],
        "CREATE TABLE next (a INTEGER) STRICT;",
    ];
    let store = Store::open_with(&dir.db(), &two).unwrap();
    assert_eq!(store.schema_version().unwrap(), 2);
}

fn raw(store: &Store, sql: &str) -> Result<usize, rusqlite::Error> {
    store.conn.execute(sql, [])
}

/// The schema refuses with `message`, and the caller of the crate gets the error
/// of that reason, not a bare [`Error::Sqlite`].
fn refused_by(result: Result<usize, rusqlite::Error>, message: &str) {
    let e = match result {
        Err(e) => e,
        Ok(n) => panic!("expected {message}, statement changed {n} rows"),
    };
    assert!(
        e.to_string().contains(message),
        "expected {message}, got {e}"
    );
    let reason = match message {
        "idris:S9" => "revocations of Cur are not kept (S9)",
        "idris:policy-not-newer" => "policy revision is not newer than Cur",
        "idris:append-only" => "refused by the schema: append-only record",
        "idris:sealed" => "refused by the schema: revocations of an accepted revision",
        "idris:cur" => "refused by the schema: Cur",
        "idris:closed-list" => "refused by the schema: closed list",
        "idris:watermark" => "refused by the schema: watermark",
        "idris:audit-time" => "refused by the schema: audit record time",
        "idris:audit-shape" => "refused by the schema: audit record shape",
        other => panic!("no error is named for {other}"),
    };
    assert_eq!(Error::from(e).to_string(), reason);
}

#[test]
fn schema_keeps_the_watermark_from_going_back() {
    let dir = TempDir::new("wm-schema");
    let mut store = Store::open(&dir.db()).unwrap();
    store.begin(|| Time(100)).unwrap().commit().unwrap();
    refused_by(
        raw(&store, "UPDATE watermark SET t = 99"),
        "idris:watermark",
    );
    refused_by(raw(&store, "DELETE FROM watermark"), "idris:watermark");
    refused_by(
        raw(
            &store,
            "INSERT OR REPLACE INTO watermark (one, t) VALUES (1, 5)",
        ),
        "idris:watermark",
    );
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    raw(&store, "UPDATE watermark SET t = 101").unwrap();
}

fn policy_rev(iss: u64, rve: &[([u8; 32], u64)]) -> Object {
    use idris_core::{Digest, EvId};
    idris_codec::write_policy(&idris_evidence_core::Policy {
        pid: PolicyId(Digest([0; 32])),
        iss: Time(iss),
        delta: 100_000,
        rules: vec![],
        rvb: vec![],
        rvo: vec![],
        rve: rve
            .iter()
            .map(|&(e, t)| (EvId(Digest(e)), Time(t)))
            .collect(),
        rva: vec![],
        auth: vec![],
    })
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Two published revisions p1 (iss 100) and p2 (iss 200, Cur), and p3
/// (iss 300) written to PolicyStore but not Cur, which drops the revocation.
fn store_with_policies(dir: &TempDir) -> (Store, [Object; 3]) {
    let mut store = Store::open(&dir.db()).unwrap();
    let p = [
        policy_rev(100, &[([1; 32], 20)]),
        policy_rev(200, &[([1; 32], 20)]),
        policy_rev(300, &[]),
    ];
    for (t, rev) in [(100, &p[0]), (200, &p[1])] {
        let mut tr = store.begin(|| Time(t)).unwrap();
        tr.publish_policy(rev, EPS).unwrap();
        tr.commit().unwrap();
    }
    store
        .conn
        .execute(
            "INSERT INTO policy_revision (pid, schema, iss, delta, body) VALUES (?1, 1, 300, 30, x'00')",
            [&p[2].address.0[..]],
        )
        .unwrap();
    (store, p)
}

#[test]
fn schema_moves_cur_only_forward() {
    let dir = TempDir::new("cur-schema");
    let (store, p) = store_with_policies(&dir);
    let set = |rev: &Object| format!("UPDATE current_policy SET pid = x'{}'", hex(&rev.address.0));
    refused_by(raw(&store, &set(&p[0])), "idris:policy-not-newer");
    refused_by(raw(&store, &set(&p[1])), "idris:policy-not-newer");
    refused_by(raw(&store, &set(&p[2])), "idris:S9");
    refused_by(raw(&store, "DELETE FROM current_policy"), "idris:cur");
    refused_by(
        raw(
            &store,
            &format!(
                "INSERT OR REPLACE INTO current_policy (one, pid) VALUES (1, x'{}')",
                hex(&p[0].address.0)
            ),
        ),
        "idris:cur",
    );
    assert_eq!(
        store.current_policy().unwrap().unwrap().pid,
        PolicyId(p[1].address)
    );
}

#[test]
fn schema_keeps_policy_store_append_only() {
    let dir = TempDir::new("pol-schema");
    let (store, p) = store_with_policies(&dir);
    let cur = hex(&p[1].address.0);
    refused_by(
        raw(&store, "UPDATE policy_revision SET iss = iss + 1000"),
        "idris:append-only",
    );
    refused_by(
        raw(&store, "DELETE FROM policy_revision"),
        "idris:append-only",
    );
    refused_by(
        raw(
            &store,
            &format!(
                "INSERT OR REPLACE INTO policy_revision (pid, schema, iss, delta, body) \
                 VALUES (x'{cur}', 1, 900, 30, x'00')"
            ),
        ),
        "idris:append-only",
    );
    refused_by(
        raw(&store, "UPDATE policy_revocation SET theta = 99"),
        "idris:append-only",
    );
    refused_by(
        raw(&store, "DELETE FROM policy_revocation"),
        "idris:append-only",
    );
    // Cur and older revisions are sealed: no revocation can be added to them.
    for rev in [&p[0], &p[1]] {
        refused_by(
            raw(
                &store,
                &format!(
                    "INSERT INTO policy_revocation (pid, list, id, theta) \
                     VALUES (x'{}', 0, x'{}', 5)",
                    hex(&rev.address.0),
                    hex(&[7; 32])
                ),
            ),
            "idris:sealed",
        );
    }
}

#[test]
fn audit_log_has_no_column_that_holds_text() {
    let dir = TempDir::new("audit-columns");
    let store = Store::open(&dir.db()).unwrap();
    let strict: i64 = store
        .conn
        .query_row(
            "SELECT strict FROM pragma_table_list WHERE name = 'audit_log'",
            [],
            |r| r.get(0),
        )
        .unwrap();
    assert_eq!(strict, 1);
    let mut st = store
        .conn
        .prepare("SELECT name, type FROM pragma_table_info('audit_log')")
        .unwrap();
    let columns: Vec<(String, String)> = st
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    assert_eq!(columns.len(), 16);
    for (name, ty) in &columns {
        assert!(ty == "INTEGER" || ty == "BLOB", "{name}: {ty}");
    }
}

#[test]
fn schema_keeps_audit_log_append_only_and_in_time() {
    let dir = TempDir::new("audit-schema");
    let (mut store, p) = store_with_policies(&dir);
    store.begin(|| Time(300)).unwrap().commit().unwrap();
    let cur = hex(&p[1].address.0);
    refused_by(
        raw(&store, "UPDATE audit_log SET t = 0"),
        "idris:append-only",
    );
    refused_by(raw(&store, "DELETE FROM audit_log"), "idris:append-only");
    refused_by(
        raw(
            &store,
            &format!(
                "INSERT OR REPLACE INTO audit_log (seq, t, event, ppid) VALUES (1, 300, 1, x'{cur}')"
            ),
        ),
        "idris:append-only",
    );
    refused_by(
        raw(
            &store,
            &format!("INSERT INTO audit_log (t, event, ppid) VALUES (299, 1, x'{cur}')"),
        ),
        "idris:audit-time",
    );
    // A text value in a BLOB column is refused by STRICT.
    let text = raw(
        &store,
        &format!(
            "INSERT INTO audit_log (t, event, op, outcome, ppid, subj, ter, pur, obj) \
             VALUES (300, 2, 14, 0, x'{cur}', x'0000000000000000', x'0000000000000000', \
             x'0000000000000001', 'source text of the book, 32 chars')"
        ),
    );
    assert!(
        text.unwrap_err()
            .to_string()
            .contains("cannot store TEXT value")
    );
    refused_by(
        raw(&store, "UPDATE audit_event SET name = 'x'"),
        "idris:append-only",
    );
    raw(
        &store,
        &format!("INSERT INTO audit_log (t, event, ppid) VALUES (300, 1, x'{cur}')"),
    )
    .unwrap();
}

#[test]
fn schema_keeps_provenance_append_only() {
    let dir = TempDir::new("prov-schema");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.record_provenance(&Provenance {
        obj: idris_core::Digest([1; 32]),
        kind: ObjectKind::Entry,
        method: Method::Acquisition,
        source: idris_core::Digest([2; 32]),
        declared: None,
    })
    .unwrap();
    tr.commit().unwrap();
    let (one, two) = (hex(&[1; 32]), hex(&[2; 32]));
    refused_by(
        raw(&store, "UPDATE provenance SET declared = x'00'"),
        "idris:append-only",
    );
    refused_by(raw(&store, "DELETE FROM provenance"), "idris:append-only");
    refused_by(
        raw(
            &store,
            &format!(
                "INSERT OR REPLACE INTO provenance (obj, kind, method, source, core_version, t) \
                 VALUES (x'{one}', 4, 2, x'{two}', 'forged', 100)"
            ),
        ),
        "idris:append-only",
    );
    refused_by(
        raw(
            &store,
            &format!(
                "INSERT INTO provenance (obj, kind, method, source, core_version, t) \
                 VALUES (x'{one}', 4, 1, x'{two}', '0', 99)"
            ),
        ),
        "idris:audit-time",
    );
    refused_by(raw(&store, "DELETE FROM object_kind"), "idris:append-only");
    refused_by(
        raw(&store, "UPDATE provenance_method SET name = 'x'"),
        "idris:append-only",
    );
}

#[test]
fn schema_keeps_the_closed_lists() {
    let dir = TempDir::new("lists-schema");
    let store = Store::open(&dir.db()).unwrap();
    for table in ["audit_event", "object_kind", "provenance_method"] {
        refused_by(
            raw(
                &store,
                &format!("UPDATE {table} SET name = 'x' WHERE id = 1"),
            ),
            "idris:append-only",
        );
        refused_by(
            raw(
                &store,
                &format!("DELETE FROM {table} WHERE id = (SELECT max(id) FROM {table})"),
            ),
            "idris:append-only",
        );
        // A new value comes only with a migration that also checks its shape.
        refused_by(
            raw(
                &store,
                &format!("INSERT INTO {table} (id, name) VALUES (99, 'anything')"),
            ),
            "idris:closed-list",
        );
    }
}

#[test]
fn schema_checks_the_shape_of_audit_records() {
    let dir = TempDir::new("audit-shape");
    let (mut store, p) = store_with_policies(&dir);
    let mut tr = store.begin(|| Time(300)).unwrap();
    let did = tr
        .decide(&Decision {
            op: idris_core::Op::Offline,
            ctx: idris_core::Context {
                subj: idris_core::SubjId(1),
                ter: idris_core::TerrId(0),
                pur: idris_core::PurpId(1),
            },
            obj: idris_core::RevId(idris_core::Digest([7; 32])),
            ppid: PolicyId(p[1].address),
            outcome: Outcome::Allow,
            lease: Time(1000),
        })
        .unwrap();
    tr.commit().unwrap();
    let (cur, obj) = (hex(&p[1].address.0), hex(&[7; 32]));
    refused_by(
        raw(
            &store,
            &format!("INSERT INTO audit_log (t, event, op, ppid) VALUES (300, 1, 14, x'{cur}')"),
        ),
        "idris:audit-shape",
    );
    let exec = |extra_cols: &str, extra_vals: &str| {
        format!(
            "INSERT INTO audit_log (t, event, op, ppid, subj, ter, pur, obj, decision{extra_cols}) \
             VALUES (300, 3, 14, x'{cur}', x'0000000000000001', x'0000000000000000', \
             x'0000000000000001', x'{obj}', {}{extra_vals})",
            did.0
        )
    };
    for (cols, vals) in [
        (", lease", ", 1000"),
        (", outcome", ", 0"),
        (", unit, page", &format!(", x'{obj}', 3")[..]),
        (", off", ", 4"),
    ] {
        refused_by(raw(&store, &exec(cols, vals)), "idris:audit-shape");
    }
    raw(&store, &exec(", off, len", ", 4, 2")).unwrap();
}

#[test]
fn connection_settings_of_adr_0015() {
    let dir = TempDir::new("pragmas");
    let store = Store::open(&dir.db()).unwrap();
    let get = |p: &str| -> String {
        store
            .conn
            .pragma_query_value(None, p, |r| r.get::<_, rusqlite::types::Value>(0))
            .map(|v| match v {
                rusqlite::types::Value::Integer(i) => i.to_string(),
                rusqlite::types::Value::Text(s) => s,
                other => format!("{other:?}"),
            })
            .unwrap()
    };
    assert_eq!(get("locking_mode"), "exclusive");
    assert_eq!(get("journal_mode"), "wal");
    assert_eq!(get("synchronous"), "2"); // FULL
    assert_eq!(get("foreign_keys"), "1");
    assert_eq!(get("recursive_triggers"), "1");
    assert_eq!(get("secure_delete"), "1");
    assert!(!dir.db().with_extension("sqlite-shm").exists());
}

#[test]
fn replace_is_refused_also_without_recursive_triggers() {
    // The *_once triggers do not depend on the connection setting.
    let dir = TempDir::new("replace-plain");
    let (mut store, p) = store_with_policies(&dir);
    let mut tr = store.begin(|| Time(300)).unwrap();
    tr.record_provenance(&Provenance {
        obj: idris_core::Digest([1; 32]),
        kind: ObjectKind::Entry,
        method: Method::Acquisition,
        source: idris_core::Digest([2; 32]),
        declared: None,
    })
    .unwrap();
    tr.commit().unwrap();
    store
        .conn
        .pragma_update(None, "recursive_triggers", "OFF")
        .unwrap();
    let (old, cur) = (hex(&p[0].address.0), hex(&p[1].address.0));
    let (one, two) = (hex(&[1; 32]), hex(&[2; 32]));
    for (sql, message) in [
        (
            "REPLACE INTO watermark (one, t) VALUES (1, 5)".to_string(),
            "idris:watermark",
        ),
        (
            format!("REPLACE INTO current_policy (one, pid) VALUES (1, x'{old}')"),
            "idris:cur",
        ),
        (
            format!(
                "REPLACE INTO policy_revision (pid, schema, iss, delta, body) \
                 VALUES (x'{cur}', 1, 900, 30, x'00')"
            ),
            "idris:append-only",
        ),
        (
            format!("REPLACE INTO audit_log (seq, t, event, ppid) VALUES (1, 300, 1, x'{cur}')"),
            "idris:append-only",
        ),
        (
            format!(
                "REPLACE INTO provenance (obj, kind, method, source, core_version, t) \
                 VALUES (x'{one}', 4, 2, x'{two}', 'forged', 300)"
            ),
            "idris:append-only",
        ),
    ] {
        refused_by(raw(&store, &sql), message);
    }
    assert_eq!(store.watermark().unwrap(), Some(Time(300)));
    assert_eq!(
        store.current_policy().unwrap().unwrap().pid,
        PolicyId(p[1].address)
    );
}

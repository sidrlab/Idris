// SPDX-License-Identifier: MPL-2.0
//! Tests that need the private connection: the schema as the second line of
//! defence (ADR-0015), probed with raw SQL that bypasses the typed API.

mod audit;
#[path = "../tests/common/mod.rs"]
mod common;
mod content;
mod crash;
mod request;
mod show;
mod source;
mod unit;

use common::{EPS, TempDir};
use idris_codec::Object;

use super::*;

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
    let store = Store::open_with(&dir.db(), &migrate::MIGRATIONS[..1]).unwrap();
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

#[test]
fn later_migrations_keep_the_records_of_the_first() {
    let dir = TempDir::new("later-migrations");
    let mut store = Store::open_with(&dir.db(), &migrate::MIGRATIONS[..1]).unwrap();
    let rev = policy_rev(100, &[]);
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&rev, EPS).unwrap();
    tr.commit().unwrap();
    drop(store);
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.schema_version().unwrap(), LATEST_SCHEMA);
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    let ppid = PolicyId(rev.address);
    assert_eq!(store.current_policy().unwrap().unwrap().pid, ppid);
    assert_eq!(
        store.audit_records().unwrap(),
        [AuditRecord {
            seq: 1,
            t: Time(100),
            event: AuditEvent::PolicyPublished { ppid },
        }]
    );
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
        "idris:ppid" => "policy revision is not Cur",
        "idris:release-key" => "release key is not the current one",
        "idris:content" => "refused by the schema: content of a source",
        "idris:fresh" => "decision outside the freshness of its policy",
        other => panic!("no error is named for {other}"),
    };
    assert_eq!(Error::from(e).to_string(), reason);
}

/// The table refuses the insert `whole` with any of `wrong` in the place of `value`.
fn refuses_values(store: &Store, whole: &str, value: &str, wrong: &[&str]) {
    assert_eq!(whole.matches(value).count(), 1, "{value}");
    for wrong in wrong {
        let e = raw(store, &whole.replace(value, wrong)).unwrap_err();
        let e = e.to_string();
        let by_the_table = ["CHECK", "NOT NULL"].map(|c| format!("{c} constraint failed"));
        assert!(
            by_the_table.iter().any(|c| e.contains(c)),
            "{value} -> {wrong}: {e}"
        );
    }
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
    assert_eq!(columns.len(), 19);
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

/// Allow of the operation with the code `op` for the revision 7 under `rev`.
fn insert_decision(rev: &Object, op: u8, t: u64, lease: u64) -> String {
    format!(
        "INSERT INTO audit_log (t, event, op, outcome, ppid, subj, ter, pur, obj, lease) \
         VALUES ({t}, 2, {op}, 0, x'{}', x'0000000000000001', x'0000000000000000', \
         x'0000000000000001', x'{}', {lease})",
        hex(&rev.address.0),
        hex(&[7; 32])
    )
}

/// The store takes the outcome and the lease from Π itself; this is the second line.
#[test]
fn schema_ties_a_decision_to_cur_and_its_freshness() {
    let dir = TempDir::new("decide-schema");
    let (mut store, p) = store_with_policies(&dir);
    let at = |store: &mut Store, t| store.begin(|| Time(t)).unwrap().commit().unwrap();
    // Cur has iss 200 and Δ 100 000. W = 200.
    refused_by(
        raw(&store, &insert_decision(&p[0], 14, 200, 1000)),
        "idris:ppid",
    );
    refused_by(
        raw(&store, &insert_decision(&p[1], 14, 200, 100_201)),
        "idris:fresh",
    );
    raw(&store, &insert_decision(&p[1], 14, 200, 100_200)).unwrap();
    // The lease is after the moment, and the operation is one of Prot, from 3 on.
    refused_by(
        raw(&store, &insert_decision(&p[1], 14, 200, 200)),
        "idris:audit-shape",
    );
    raw(&store, &insert_decision(&p[1], 14, 200, 201)).unwrap();
    refused_by(
        raw(&store, &insert_decision(&p[1], 2, 200, 1000)),
        "idris:audit-shape",
    );
    raw(&store, &insert_decision(&p[1], 3, 200, 1000)).unwrap();
    // Π has ended.
    at(&mut store, 100_200);
    refused_by(
        raw(&store, &insert_decision(&p[1], 14, 100_200, 100_201)),
        "idris:fresh",
    );

    // Π has not begun: published at 100 with iss = 150.
    let dir = TempDir::new("decide-early");
    let mut store = Store::open(&dir.db()).unwrap();
    let early = policy_rev(150, &[]);
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&early, EPS).unwrap();
    tr.commit().unwrap();
    at(&mut store, 149);
    refused_by(
        raw(&store, &insert_decision(&early, 14, 149, 1000)),
        "idris:fresh",
    );
    at(&mut store, 150);
    raw(&store, &insert_decision(&early, 14, 150, 1000)).unwrap();
}

#[test]
fn schema_checks_the_shape_of_audit_records() {
    let dir = TempDir::new("audit-shape");
    let (mut store, p) = store_with_policies(&dir);
    store.begin(|| Time(300)).unwrap().commit().unwrap();
    raw(&store, &insert_decision(&p[1], 14, 300, 1000)).unwrap();
    let did = store.conn.last_insert_rowid();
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
             x'0000000000000001', x'{obj}', {did}{extra_vals})"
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

fn insert_key(key_id: u8, t: u64) -> String {
    format!(
        "INSERT INTO release_key (key_id, public, t) VALUES (x'{}', x'{}', {t})",
        hex(&[key_id; 32]),
        hex(&[key_id + 100; 32])
    )
}

/// [`store_with_policies`] at W = 300 with the keys 1 and then 2, the current one.
fn store_with_keys(dir: &TempDir) -> (Store, [Object; 3]) {
    let (mut store, p) = store_with_policies(dir);
    store.begin(|| Time(300)).unwrap().commit().unwrap();
    raw(&store, &insert_key(1, 300)).unwrap();
    raw(&store, &insert_key(2, 300)).unwrap();
    (store, p)
}

#[test]
fn schema_keeps_release_keys_append_only_and_in_time() {
    let dir = TempDir::new("key-schema");
    let (store, _) = store_with_keys(&dir);
    refused_by(
        raw(&store, "UPDATE release_key SET public = key_id"),
        "idris:append-only",
    );
    refused_by(raw(&store, "DELETE FROM release_key"), "idris:append-only");
    // A key cannot be added again and so become the current one.
    refused_by(raw(&store, &insert_key(1, 300)), "idris:append-only");
    for t in [299, 301] {
        refused_by(raw(&store, &insert_key(3, t)), "idris:audit-time");
    }
    raw(&store, &insert_key(3, 300)).unwrap();
}

#[test]
fn schema_holds_only_32_bytes_as_a_release_key() {
    let dir = TempDir::new("key-width");
    let (store, _) = store_with_keys(&dir);
    let whole = hex(&[7; 32]);
    let insert = |id: &str, public: &str| {
        raw(
            &store,
            &format!("INSERT INTO release_key (key_id, public, t) VALUES ({id}, {public}, 300)"),
        )
    };
    let whole = format!("x'{whole}'");
    for wrong in [
        format!("x'{}'", hex(&[7; 31])),
        format!("x'{}'", hex(&[7; 33])),
        "NULL".to_string(),
    ] {
        assert!(insert(&wrong, &whole).is_err(), "key_id {wrong}");
        assert!(insert(&whole, &wrong).is_err(), "public {wrong}");
    }
    insert(&whole, &whole).unwrap();
}

/// A release at t = 300 with the given columns beside `t` and `event`.
fn insert_release(columns: &[(&str, String)]) -> String {
    let names: String = columns.iter().map(|(n, _)| format!(", {n}")).collect();
    let values: String = columns.iter().map(|(_, v)| format!(", {v}")).collect();
    format!("INSERT INTO audit_log (t, event{names}) VALUES (300, 4{values})")
}

#[test]
fn schema_checks_the_shape_of_a_release() {
    let dir = TempDir::new("release-shape");
    let (store, p) = store_with_keys(&dir);
    let blob = |b: &[u8]| format!("x'{}'", hex(b));
    let base = [
        ("ppid", blob(&p[1].address.0)),
        ("rqid", blob(&[5; 32])),
        ("key_id", blob(&[2; 32])),
    ];
    // Without the Reason the unit was released, with it the whole unit is withheld.
    raw(&store, &insert_release(&base)).unwrap();
    for reason in 0..=5 {
        let mut columns = base.to_vec();
        columns.push(("reason", reason.to_string()));
        raw(&store, &insert_release(&columns)).unwrap();
    }
    for missing in 0..base.len() {
        let mut columns = base.to_vec();
        columns.remove(missing);
        refused_by(raw(&store, &insert_release(&columns)), "idris:audit-shape");
    }
    for (name, value) in [
        ("op", "0".to_string()),
        ("outcome", "0".to_string()),
        ("subj", blob(&[0; 8])),
        ("ter", blob(&[0; 8])),
        ("pur", blob(&[0; 8])),
        ("obj", blob(&[7; 32])),
        ("unit", blob(&[7; 32])),
        ("off", "0".to_string()),
        ("len", "1".to_string()),
        ("page", "0".to_string()),
        ("decision", "1".to_string()),
        ("lease", "400".to_string()),
    ] {
        let mut columns = base.to_vec();
        columns.push((name, value));
        refused_by(raw(&store, &insert_release(&columns)), "idris:audit-shape");
    }
    for (name, value) in [
        ("rqid", blob(&[5; 31])),
        ("rqid", blob(&[5; 33])),
        ("reason", "-1".to_string()),
        ("reason", "6".to_string()),
    ] {
        let mut columns: Vec<_> = base.iter().filter(|c| c.0 != name).cloned().collect();
        columns.push((name, value));
        let e = raw(&store, &insert_release(&columns)).unwrap_err();
        assert!(e.to_string().contains("CHECK constraint failed"), "{e}");
    }
}

#[test]
fn schema_ties_a_release_to_cur_and_the_current_key() {
    let dir = TempDir::new("release-current");
    let (store, p) = store_with_keys(&dir);
    let release = |ppid: &[u8], key_id: u8| {
        insert_release(&[
            ("ppid", format!("x'{}'", hex(ppid))),
            ("rqid", format!("x'{}'", hex(&[5; 32]))),
            ("key_id", format!("x'{}'", hex(&[key_id; 32]))),
        ])
    };
    let (old, cur) = (&p[0].address.0, &p[1].address.0);
    refused_by(raw(&store, &release(old, 2)), "idris:ppid");
    refused_by(raw(&store, &release(cur, 1)), "idris:release-key");
    refused_by(raw(&store, &release(cur, 9)), "idris:release-key");
    raw(&store, &release(cur, 2)).unwrap();
}

#[test]
fn stored_reason_is_the_number_of_the_specification() {
    // A1-r5 Def. 9.2. The gate does not give 4, invalid_context.
    use idris_evidence_core::UnitRefusal;
    let dir = TempDir::new("release-reason");
    let (mut store, p) = store_with_keys(&dir);
    let release = |reason| Release {
        ppid: PolicyId(p[1].address),
        rqid: idris_core::Digest([5; 32]),
        key_id: idris_core::Digest([2; 32]),
        reason,
    };
    for (reason, number) in [
        (None, None),
        (Some(UnitRefusal::MalformedUnit), Some(0)),
        (Some(UnitRefusal::InvalidSnapshot), Some(1)),
        (Some(UnitRefusal::InvalidPolicy), Some(2)),
        (Some(UnitRefusal::StalePolicy), Some(3)),
        (Some(UnitRefusal::InvalidUnit), Some(5)),
    ] {
        let mut tr = store.begin(|| Time(300)).unwrap();
        tr.record_release(&release(reason)).unwrap();
        tr.commit().unwrap();
        let stored: Option<i64> = store
            .conn
            .query_row(
                "SELECT reason FROM audit_log ORDER BY seq DESC LIMIT 1",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(stored, number, "{reason:?}");
    }
    raw(
        &store,
        "INSERT INTO audit_log (t, event, ppid, rqid, key_id, reason) \
         SELECT t, event, ppid, rqid, key_id, 4 FROM audit_log ORDER BY seq DESC LIMIT 1",
    )
    .unwrap();
    assert!(matches!(
        store.audit_records(),
        Err(Error::Corrupt("reason"))
    ));
}

#[test]
fn stored_audit_record_with_a_negative_number_is_not_read() {
    // The store never makes one, but the schema has no CHECK for `seq`.
    let dir = TempDir::new("audit-negative");
    let (store, p) = store_with_policies(&dir);
    let cur = hex(&p[1].address.0);
    raw(
        &store,
        &format!("INSERT INTO audit_log (seq, t, event, ppid) VALUES (-1, 200, 1, x'{cur}')"),
    )
    .unwrap();
    assert!(matches!(
        store.audit_records(),
        Err(Error::Corrupt("integer"))
    ));
}

#[test]
fn stored_key_with_another_key_id_is_not_read() {
    // The keys of `store_with_keys` are written past the API, with an invented key_id.
    let dir = TempDir::new("key-corrupt");
    let (mut store, _) = store_with_keys(&dir);
    assert!(matches!(
        store.current_release_key(),
        Err(Error::Corrupt("key_id"))
    ));
    assert!(matches!(
        store.snapshot(|| Time(300), idris_core::Digest([1; 32])),
        Err(Error::Corrupt("key_id"))
    ));
}

#[test]
fn stored_policy_that_is_not_the_addressed_one_is_not_read() {
    let first = policy_rev(100, &[]);
    let pid = policy_rev(200, &[]).address;
    for body in [vec![0], first.bytes.clone()] {
        let dir = TempDir::new("policy-corrupt");
        let mut store = Store::open(&dir.db()).unwrap();
        let mut tr = store.begin(|| Time(100)).unwrap();
        tr.publish_policy(&first, EPS).unwrap();
        tr.commit().unwrap();
        store
            .conn
            .execute(
                "INSERT INTO policy_revision (pid, schema, iss, delta, body) \
                 VALUES (?1, 1, 200, 30, ?2)",
                rusqlite::params![&pid.0[..], body],
            )
            .unwrap();
        let set = format!("UPDATE current_policy SET pid = x'{}'", hex(&pid.0));
        raw(&store, &set).unwrap();
        assert!(matches!(
            store.snapshot(|| Time(300), idris_core::Digest([1; 32])),
            Err(Error::Corrupt("policy"))
        ));
    }
}

#[test]
fn schema_refuses_a_release_before_the_first_key() {
    let dir = TempDir::new("release-no-key");
    let (store, p) = store_with_policies(&dir);
    let sql = format!(
        "INSERT INTO audit_log (t, event, ppid, rqid, key_id) VALUES (200, 4, x'{}', x'{1}', x'{1}')",
        hex(&p[1].address.0),
        hex(&[5; 32])
    );
    refused_by(raw(&store, &sql), "idris:release-key");
}

#[test]
fn schema_keeps_the_fields_of_a_release_out_of_the_other_events() {
    let dir = TempDir::new("release-fields");
    let (store, p) = store_with_keys(&dir);
    let (cur, eight, obj) = (hex(&p[1].address.0), hex(&[0; 8]), hex(&[7; 32]));
    let decide = format!("300, 2, 14, 0, x'{cur}', x'{eight}', x'{eight}', x'{eight}', x'{obj}'");
    let columns = "t, event, op, outcome, ppid, subj, ter, pur, obj";
    raw(
        &store,
        &format!("INSERT INTO audit_log ({columns}, lease) VALUES ({decide}, 1000)"),
    )
    .unwrap();
    let key = format!("x'{}'", hex(&[2; 32]));
    for (name, value) in [("rqid", &key[..]), ("key_id", &key[..]), ("reason", "0")] {
        for (columns, values) in [
            ("t, event, ppid".to_string(), format!("300, 1, x'{cur}'")),
            (format!("{columns}, lease"), format!("{decide}, 1000")),
            (
                "t, event, op, ppid, subj, ter, pur, obj, decision".to_string(),
                format!(
                    "300, 3, 14, x'{cur}', x'{eight}', x'{eight}', x'{eight}', x'{obj}', \
                     (SELECT max(seq) FROM audit_log WHERE event = 2)"
                ),
            ),
        ] {
            let insert = |columns: &str, values: &str| {
                raw(
                    &store,
                    &format!("INSERT INTO audit_log ({columns}) VALUES ({values})"),
                )
            };
            refused_by(
                insert(&format!("{columns}, {name}"), &format!("{values}, {value}")),
                "idris:audit-shape",
            );
            insert(&columns, &values).unwrap();
        }
    }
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
    assert_eq!(get("temp_store"), "2"); // MEMORY
    assert!(!dir.db().with_extension("sqlite-shm").exists());
}

#[test]
fn replace_is_refused_also_without_recursive_triggers() {
    // The *_once triggers do not depend on the connection setting.
    let dir = TempDir::new("replace-plain");
    let (mut store, p) = store_with_keys(&dir);
    let mut tr = store.begin(|| Time(300)).unwrap();
    tr.record_provenance(&Provenance {
        obj: idris_core::Digest([1; 32]),
        kind: ObjectKind::Entry,
        method: Method::Acquisition,
        source: idris_core::Digest([2; 32]),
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
        (
            insert_key(1, 300).replace("INSERT", "REPLACE"),
            "idris:append-only",
        ),
        (
            insert_key(3, 300)
                .replace("INSERT", "REPLACE")
                .replace("(key_id", "(seq, key_id")
                .replace("(x'", "(1, x'"),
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

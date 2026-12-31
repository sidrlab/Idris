// SPDX-License-Identifier: MPL-2.0
//! The content of the sources past the API: what the schema of the migration 0003 refuses,
//! damaged bytes, a stop between the steps of an import or a cleanup, and a checkpoint that
//! does not go through.

use idris_codec::write_anchor;
use idris_core::{Digest, FacId, PageIdx, RevId};
use idris_evidence_core::{Anchor, AnchorStatus, Policy, PolicyDecision};
use idris_package::Package;

use super::common::{
    CTX, DELTA, EPS, FOREVER, TempDir, leaves_a_trace, package, pair, storage_policy,
};
use super::{hex, raw, refused_by};
use crate::cleanup::checkpoint;
use crate::import::{Records, within_limit};
use crate::*;

pub(super) fn publish(store: &mut Store, t: u64, policy: &Policy) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    let rev = idris_codec::write_policy(policy);
    tr.publish_policy(&rev, EPS).unwrap();
    tr.commit().unwrap();
}

pub(super) fn import(store: &mut Store, t: u64, package: &Package) -> Result<Import, Error> {
    store.import_package(|| Time(t), &CTX, package)
}

pub(super) fn at(store: &mut Store, t: u64) {
    store.begin(|| Time(t)).unwrap().commit().unwrap();
}

fn book() -> Package {
    package("a", b"pdf", "text", &[(0, 4)])
}

/// Π from 100 on that allows storage of `book` and revokes it at `revoked`.
fn policy(book: &Package, revoked: &[u64]) -> Policy {
    let rvo: Vec<_> = revoked.iter().map(|t| (book.rev(), *t)).collect();
    storage_policy(100, DELTA, &[(book.rev(), FOREVER)], &rvo)
}

/// A database with `book`, imported at 100 under `policy`.
fn store_with(dir: &TempDir, book: &Package, policy: &Policy) -> Store {
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, policy);
    assert_eq!(import(&mut store, 100, book).unwrap(), Import::Imported);
    store
}

pub(super) fn blob(b: &[u8]) -> String {
    format!("x'{}'", hex(b))
}

fn insert_text(rev: &[u8], obj: &[u8]) -> String {
    let (rev, obj) = (blob(rev), blob(obj));
    format!("INSERT INTO text_revision (rev, obj, body) VALUES ({rev}, {obj}, x'00')")
}

fn insert_pdf(fac: &[u8]) -> String {
    let fac = blob(fac);
    format!("INSERT INTO facsimile_revision (fac, body) VALUES ({fac}, x'00')")
}

/// The record at W under Cur of a cleanup of `rev`, 5, or of its units only, 6.
pub(super) fn insert_cleanup(event: u8, rev: &[u8], outcome: i64) -> String {
    format!(
        "INSERT INTO audit_log (t, event, outcome, ppid, subj, ter, pur, obj) \
         SELECT t, {event}, {outcome}, pid, zeroblob(8), zeroblob(8), zeroblob(8), {} \
         FROM watermark, current_policy",
        blob(rev)
    )
}

#[test]
fn schema_keeps_anchors_and_manifests_append_only() {
    let dir = TempDir::new("content-append-only");
    let book = book();
    let store = store_with(&dir, &book, &policy(&book, &[]));
    for (table, key) in [("anchor", "aid"), ("package_manifest", "digest")] {
        for sql in [
            format!("UPDATE {table} SET body = x'00'"),
            format!("DELETE FROM {table}"),
            format!("INSERT INTO {table} SELECT * FROM {table}"),
            format!("REPLACE INTO {table} SELECT * FROM {table}"),
        ] {
            refused_by(raw(&store, &sql), "idris:append-only");
        }
        // The keys are addresses.
        let short = format!("SELECT x'00' AS {key}");
        assert!(raw(&store, &format!("INSERT INTO {table} ({key}) {short}")).is_err());
    }
}

/// Without recursive_triggers REPLACE deletes the old row in silence.
#[test]
fn replace_of_content_is_refused_also_without_recursive_triggers() {
    let dir = TempDir::new("content-replace");
    let book = book();
    let store = store_with(&dir, &book, &policy(&book, &[]));
    store
        .conn
        .pragma_update(None, "recursive_triggers", "OFF")
        .unwrap();
    for table in [
        "anchor",
        "package_manifest",
        "text_revision",
        "facsimile_revision",
    ] {
        let sql = format!("REPLACE INTO {table} SELECT * FROM {table}");
        refused_by(raw(&store, &sql), "idris:append-only");
    }
}

#[test]
fn schema_takes_only_verified_anchors() {
    let dir = TempDir::new("content-status");
    let store = Store::open(&dir.db()).unwrap();
    let insert = |st: u8, id: u8| {
        let id = blob(&[id; 32]);
        let sql = format!(
            "INSERT INTO anchor (aid, rev, fac, st, body) VALUES ({id}, {id}, {id}, {st}, x'00')"
        );
        raw(&store, &sql)
    };
    for st in [1, 2] {
        let e = insert(st, st).unwrap_err();
        assert!(e.to_string().contains("CHECK constraint failed"), "{e}");
    }
    insert(0, 3).unwrap();
}

#[test]
fn schema_does_not_change_a_stored_text_or_pdf() {
    let dir = TempDir::new("content-update");
    let book = book();
    let store = store_with(&dir, &book, &policy(&book, &[]));
    for table in ["text_revision", "facsimile_revision"] {
        for sql in [
            format!("UPDATE {table} SET body = x'00'"),
            // At the moment of the import, so that the storage is still allowed.
            format!("INSERT INTO {table} SELECT * FROM {table}"),
        ] {
            refused_by(raw(&store, &sql), "idris:append-only");
        }
    }
}

#[test]
fn schema_takes_a_text_only_with_the_execution_of_its_storage() {
    use idris_core::Op;
    let dir = TempDir::new("content-insert");
    let mut store = Store::open(&dir.db()).unwrap();
    let rev = RevId(Digest([7; 32]));
    let mut both = storage_policy(100, DELTA, &[(rev, FOREVER)], &[]);
    both.rules.push(idris_evidence_core::Rule {
        rid: idris_core::RuleId(2),
        op: Op::Cache,
        ..both.rules[0].clone()
    });
    publish(&mut store, 100, &both);
    let allowed = |store: &mut Store, t: u64, op: Op| {
        let mut tr = store.begin(|| Time(t)).unwrap();
        let (decision, d) = tr.decide(op, &CTX, rev).unwrap();
        tr.execute(&Execution {
            decision,
            ctx: d.ctx,
            op: d.op,
            obj: d.obj,
            ppid: d.ppid,
            shown: Shown::Object,
        })
        .unwrap();
        tr.commit().unwrap();
    };
    // The PDF is not there: with the whole statement as a transaction only the triggers
    // that come before COMMIT can answer `idris:content`.
    let insert = |store: &Store, rev: u8| raw(store, &insert_text(&[rev; 32], &[8; 32]));
    refused_by(insert(&store, 7), "idris:content");
    // A decision alone is not enough, whatever it says.
    for (rev, outcome) in [(7, PolicyDecision::Allow), (6, PolicyDecision::Unknown)] {
        let mut tr = store.begin(|| Time(100)).unwrap();
        let decided = tr.decide(Op::Storage, &CTX, RevId(Digest([rev; 32])));
        assert_eq!(decided.unwrap().1.outcome, outcome);
        tr.commit().unwrap();
        refused_by(insert(&store, rev), "idris:content");
    }
    allowed(&mut store, 100, Op::Cache);
    refused_by(insert(&store, 7), "idris:content");
    allowed(&mut store, 100, Op::Storage);
    refused_by(insert(&store, 6), "idris:content");
    at(&mut store, 101);
    refused_by(insert(&store, 7), "idris:content");
    allowed(&mut store, 101, Op::Storage);
    publish(
        &mut store,
        101,
        &storage_policy(101, DELTA, &[(rev, FOREVER)], &[]),
    );
    refused_by(insert(&store, 7), "idris:content");

    // Allowed now, but not without the PDF at the end of the transaction.
    allowed(&mut store, 101, Op::Storage);
    let e = insert(&store, 7).unwrap_err();
    assert!(
        e.to_string().contains("FOREIGN KEY constraint failed"),
        "{e}"
    );
    refused_by(raw(&store, &insert_pdf(&[8; 32])), "idris:content");
    raw(&store, "BEGIN").unwrap();
    insert(&store, 7).unwrap();
    refused_by(raw(&store, &insert_pdf(&[9; 32])), "idris:content");
    raw(&store, &insert_pdf(&[8; 32])).unwrap();
    raw(&store, "COMMIT").unwrap();
}

#[test]
fn schema_deletes_a_text_only_with_the_record_of_its_cleanup() {
    let dir = TempDir::new("content-delete");
    let book = book();
    let mut store = store_with(&dir, &book, &policy(&book, &[]));
    let rev = book.rev().0.0;
    let delete = |store: &Store| raw(store, "DELETE FROM text_revision");
    refused_by(delete(&store), "idris:content");
    raw(&store, &insert_cleanup(5, &[7; 32], 1)).unwrap();
    refused_by(delete(&store), "idris:content");
    raw(&store, &insert_cleanup(5, &rev, 1)).unwrap();
    at(&mut store, 101);
    refused_by(delete(&store), "idris:content");
    raw(&store, &insert_cleanup(5, &rev, 1)).unwrap();
    let mut next = policy(&book, &[]);
    next.iss = Time(101);
    publish(&mut store, 101, &next);
    refused_by(delete(&store), "idris:content");

    // The PDF goes after its last text, and in a cleanup.
    let delete_pdf = |store: &Store| raw(store, "DELETE FROM facsimile_revision");
    refused_by(delete_pdf(&store), "idris:content");
    raw(&store, &insert_cleanup(5, &rev, 1)).unwrap();
    refused_by(delete_pdf(&store), "idris:content");
    assert_eq!(delete(&store).unwrap(), 1);
    at(&mut store, 102);
    refused_by(delete_pdf(&store), "idris:content");
    raw(&store, &insert_cleanup(5, &rev, 1)).unwrap();
    next.iss = Time(102);
    publish(&mut store, 102, &next);
    refused_by(delete_pdf(&store), "idris:content");
    raw(&store, &insert_cleanup(5, &rev, 1)).unwrap();
    assert_eq!(delete_pdf(&store).unwrap(), 1);
}

#[test]
fn schema_checks_the_shape_of_a_cleanup() {
    let dir = TempDir::new("content-shape");
    let book = book();
    let store = store_with(&dir, &book, &policy(&book, &[]));
    for event in [5, 6] {
        refused_by(
            raw(&store, &insert_cleanup(event, &[7; 32], 0)),
            "idris:audit-shape",
        );
        for outcome in 1..=3 {
            raw(&store, &insert_cleanup(event, &[7; 32], outcome)).unwrap();
        }
        let whole = insert_cleanup(event, &[7; 32], 1);
        for (value, null) in [
            (
                &format!("{event}, 1, pid")[..],
                &format!("{event}, NULL, pid")[..],
            ),
            ("1, pid,", "1, NULL,"),
            ("pid, zeroblob(8)", "pid, NULL"),
            (
                "zeroblob(8), zeroblob(8), zeroblob(8)",
                "zeroblob(8), NULL, zeroblob(8)",
            ),
            ("zeroblob(8), x'", "NULL, x'"),
            (&blob(&[7; 32])[..], "NULL"),
        ] {
            assert_eq!(whole.matches(value).count(), 1, "{value}");
            let sql = whole.replace(value, null);
            refused_by(raw(&store, &sql), "idris:audit-shape");
        }
        for (column, value) in [
            ("op", "6"),
            ("unit", "zeroblob(32)"),
            ("off", "0"),
            ("len", "1"),
            ("page", "0"),
            ("decision", "2"),
            ("lease", "1000"),
            ("rqid", "zeroblob(32)"),
            ("reason", "0"),
        ] {
            let sql = whole
                .replace("(t,", &format!("({column}, t,"))
                .replace("SELECT t,", &format!("SELECT {value}, t,"));
            refused_by(raw(&store, &sql), "idris:audit-shape");
        }
    }
}

/// Change a stored value past the triggers and the checks.
pub(super) fn damage(store: &Store, table: &str, set: &str) {
    for sql in [
        format!("DROP TRIGGER IF EXISTS {table}_no_update"),
        format!("DROP TRIGGER IF EXISTS {table}_replaced"),
        "PRAGMA ignore_check_constraints = ON".to_string(),
        "PRAGMA foreign_keys = OFF".to_string(),
    ] {
        store.conn.execute_batch(&sql).unwrap();
    }
    assert_eq!(raw(store, &format!("UPDATE {table} SET {set}")).unwrap(), 1);
    store
        .conn
        .execute_batch("PRAGMA foreign_keys = ON")
        .unwrap();
}

/// Nor does an import replace them, though it has the right ones: also when Π would not
/// allow it any more.
#[test]
fn damaged_records_are_not_read() {
    let book = book();
    let other = [9; 32];
    let mut elsewhere = book.anchors()[0].clone();
    elsewhere.rev = RevId(Digest(other));
    let of_another_text = format!("body = {}", blob(&write_anchor(&elsewhere).bytes));
    for (table, set, what) in [
        ("text_revision", "body = x'74657874ff'", "text revision"),
        ("text_revision", "body = x'746578'", "text revision"),
        (
            "text_revision",
            &format!("obj = {}", blob(&other)),
            "text revision",
        ),
        ("facsimile_revision", "body = x'00'", "facsimile revision"),
        ("package_manifest", "body = x'00'", "package manifest"),
        ("anchor", "body = x'00'", "anchor"),
        ("anchor", &of_another_text, "anchor"),
        ("anchor", &format!("rev = {}", blob(&other)), "anchor"),
        ("anchor", &format!("fac = {}", blob(&other)), "anchor"),
        ("anchor", "st = 1", "anchor"),
    ] {
        let dir = TempDir::new("content-damaged");
        let mut store = store_with(&dir, &book, &policy(&book, &[]));
        damage(&store, table, set);
        let read = match table {
            "text_revision" => store.text_revision(book.rev()).map(|_| ()),
            "facsimile_revision" => store.facsimile_revision(book.fac()).map(|_| ()),
            "package_manifest" => store.package_manifest(book.digest()).map(|_| ()),
            // An Anchor whose column names another text is found there.
            _ if set.starts_with("rev") => store.anchors(RevId(Digest(other))).map(|_| ()),
            _ => store.anchors(book.rev()).map(|_| ()),
        };
        assert!(
            matches!(read, Err(Error::Corrupt(w)) if w == what),
            "{table}: {set}: {read:?}"
        );
        if table == "anchor" && !set.starts_with("rev") {
            let snapshot = store.snapshot(|| Time(100), book.rev());
            assert!(matches!(snapshot, Err(Error::Corrupt("anchor"))), "{set}");
        }
        for t in [101, 100 + DELTA] {
            let answer = import(&mut store, t, &book);
            assert!(
                matches!(answer, Err(Error::Corrupt(w)) if w == what),
                "{table}: {set}: {answer:?}"
            );
        }
    }
}

/// Insert `anchor` past the import.
fn insert_anchor(store: &Store, anchor: &Anchor) {
    let object = write_anchor(anchor);
    store
        .conn
        .execute(
            "INSERT INTO anchor (aid, rev, fac, st, body) VALUES (?1, ?2, ?3, 0, ?4)",
            rusqlite::params![
                &object.address.0[..],
                &anchor.rev.0.0[..],
                &anchor.fac.0.0[..],
                object.bytes
            ],
        )
        .unwrap();
}

#[test]
fn anchor_whose_bytes_are_not_verified_is_not_read() {
    let dir = TempDir::new("content-candidate");
    let store = Store::open(&dir.db()).unwrap();
    let mut anchor = book().anchors()[0].clone();
    insert_anchor(&store, &anchor);
    assert_eq!(store.anchors(anchor.rev).unwrap().len(), 1);
    anchor.st = AnchorStatus::Candidate;
    insert_anchor(&store, &anchor);
    assert!(matches!(
        store.anchors(anchor.rev),
        Err(Error::Corrupt("anchor"))
    ));
}

#[test]
fn cleanup_deletes_a_damaged_text_without_reading_it() {
    let dir = TempDir::new("content-damaged-cleanup");
    let book = book();
    let mut store = store_with(&dir, &book, &policy(&book, &[200]));
    damage(&store, "text_revision", "body = x'ff'");
    store.cleanup(|| Time(200), &CTX).unwrap();
    assert_eq!(store.text_revision(book.rev()).unwrap(), None);
    assert_eq!(store.facsimile_revision(book.fac()).unwrap(), None);
}

/// The PDF looks like one without a text, but the schema would not let it go.
#[test]
fn damaged_source_of_a_text_does_not_stop_the_cleanup() {
    let dir = TempDir::new("content-damaged-source");
    let book = book();
    let mut store = store_with(&dir, &book, &policy(&book, &[200]));
    damage(
        &store,
        "text_revision",
        &format!("obj = {}", blob(&[9; 32])),
    );
    let cleaned = store.cleanup(|| Time(150), &CTX).unwrap();
    assert_eq!(cleaned.next, Some(Time(200)));
    assert!(store.facsimile_revision(book.fac()).unwrap().is_some());
    store.cleanup(|| Time(200), &CTX).unwrap();
    assert_eq!(store.facsimile_revision(book.fac()).unwrap(), None);
}

#[test]
fn limit_does_not_count_the_anchors_of_another_facsimile() {
    let spans: Vec<_> = (0..100).map(|at| (at, at + 1)).collect();
    let book = package("a", b"pdf", &"a".repeat(200), &spans);
    for (same_facsimile, fits) in [(false, true), (true, false)] {
        let dir = TempDir::new("content-limit");
        let mut store = Store::open(&dir.db()).unwrap();
        publish(&mut store, 100, &policy(&book, &[]));
        let mut more = book.anchors()[0].clone();
        more.page = PageIdx(5);
        if !same_facsimile {
            more.fac = FacId(Digest([9; 32]));
        }
        insert_anchor(&store, &more);
        match import(&mut store, 100, &book) {
            Ok(Import::Imported) if fits => {}
            Err(Error::AnchorLimit) if !fits => {}
            other => panic!("{same_facsimile}: {other:?}"),
        }
    }
}

/// The definition of docs/specs/evidence-core.md «Пределы записей», stretch by stretch,
/// against the shortcut of [`within_limit`].
#[test]
fn limit_is_that_of_every_stretch() {
    let anchor = book().anchors()[0].clone();
    // xorshift64, a fixed start: the same cases in every run.
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut below = |n: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % n
    };
    let mut fits = 0;
    const CASES: usize = 60;
    for _ in 0..CASES {
        let anchors: Vec<Anchor> = (0..100 + below(4))
            .map(|_| Anchor {
                off: below(10_150),
                len: 1 + below(100),
                ..anchor.clone()
            })
            .collect();
        let meets = |a: &Anchor, start: u64| a.off < start + 10_000 && start < a.off + a.len;
        let expected =
            (0..10_250).all(|start| anchors.iter().filter(|a| meets(a, start)).count() <= 100);
        assert_eq!(within_limit(&anchors), expected, "{anchors:?}");
        fits += usize::from(expected);
    }
    assert!((10..CASES - 10).contains(&fits), "{fits}");
}

/// The files of `dir` as a stop of the process at this moment would leave them.
fn stopped(dir: &TempDir) -> TempDir {
    let copy = TempDir::new("content-stopped");
    for file in std::fs::read_dir(dir.path()).unwrap() {
        let file = file.unwrap();
        std::fs::copy(file.path(), copy.path().join(file.file_name())).unwrap();
    }
    copy
}

#[test]
fn stop_inside_an_import_leaves_nothing_of_it() {
    let pair = pair();
    let dir = TempDir::new("content-stop-import");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(&pair, &[]));
    let mut tr = store.begin(|| Time(200)).unwrap();
    let answer = tr.import(&CTX, &Records::of(&pair)).unwrap();
    assert_eq!(answer, Import::Imported);
    let after = stopped(&dir);
    drop(tr);

    let mut store = Store::open(&after.db()).unwrap();
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    assert_eq!(store.audit_records().unwrap().len(), 1);
    assert_eq!(store.text_revision(pair.rev()).unwrap(), None);
    assert_eq!(store.facsimile_revision(pair.fac()).unwrap(), None);
    assert_eq!(store.anchors(pair.rev()).unwrap(), []);
    assert_eq!(store.package_manifest(pair.digest()).unwrap(), None);
    assert_eq!(store.provenance(pair.rev().0).unwrap(), []);
    assert_eq!(import(&mut store, 200, &pair).unwrap(), Import::Imported);
}

/// The pair in the file of the database itself, not only in the WAL.
fn settled(dir: &TempDir, pair: &Package) -> Store {
    let mut store = store_with(dir, pair, &policy(pair, &[200]));
    let cleaned = store.cleanup(|| Time(100), &CTX).unwrap();
    assert_eq!(cleaned.next, Some(Time(200)));
    store
}

#[test]
fn stop_inside_a_cleanup_leaves_the_text() {
    let pair = pair();
    let dir = TempDir::new("content-stop-cleanup");
    let mut store = settled(&dir, &pair);
    let mut tr = store.begin(|| Time(200)).unwrap();
    assert_eq!(tr.clean(&CTX).unwrap().next, None);
    let after = stopped(&dir);
    drop(tr);

    let mut store = Store::open(&after.db()).unwrap();
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    assert_eq!(store.audit_records().unwrap().len(), 3);
    assert!(store.text_revision(pair.rev()).unwrap().is_some());
    assert!(store.facsimile_revision(pair.fac()).unwrap().is_some());
    store.cleanup(|| Time(200), &CTX).unwrap();
    assert_eq!(store.text_revision(pair.rev()).unwrap(), None);
}

/// Between COMMIT and the checkpoint the text is deleted, but the file still has it. The next
/// cleanup finds nothing to delete and wipes it all the same.
#[test]
fn stop_before_the_checkpoint_is_mended_by_the_next_cleanup() {
    let pair = pair();
    let dir = TempDir::new("content-stop-checkpoint");
    let mut store = settled(&dir, &pair);
    let mut tr = store.begin(|| Time(200)).unwrap();
    tr.clean(&CTX).unwrap();
    tr.commit().unwrap();
    let after = stopped(&dir);

    let mut store = Store::open(&after.db()).unwrap();
    assert_eq!(store.text_revision(pair.rev()).unwrap(), None);
    let log = store.audit_records().unwrap();
    let left = |content: &[u8]| leaves_a_trace(&after.db(), content);
    assert!(left(pair.text().as_bytes()) && left(pair.pdf()));
    assert_eq!(store.cleanup(|| Time(201), &CTX).unwrap().next, None);
    assert!(!left(pair.text().as_bytes()) && !left(pair.pdf()));
    assert_eq!(store.audit_records().unwrap(), log);
}

/// A reader on a second connection, which the store itself never has, holds the WAL.
#[test]
fn checkpoint_that_is_not_complete_is_an_error() {
    let dir = TempDir::new("content-checkpoint");
    let writer = Connection::open(dir.db()).unwrap();
    writer.busy_timeout(std::time::Duration::ZERO).unwrap();
    // Without a WAL there is nothing to write back, and SQLite says so with −1.
    assert!(matches!(checkpoint(&writer), Err(Error::Checkpoint)));
    writer
        .execute_batch("PRAGMA journal_mode = WAL; CREATE TABLE a (b); INSERT INTO a VALUES (1);")
        .unwrap();
    let reader = Connection::open(dir.db()).unwrap();
    reader.execute_batch("BEGIN; SELECT * FROM a;").unwrap();
    writer.execute_batch("INSERT INTO a VALUES (2);").unwrap();
    assert!(matches!(checkpoint(&writer), Err(Error::Checkpoint)));
    reader.execute_batch("COMMIT;").unwrap();
    checkpoint(&writer).unwrap();
}

/// The text is deleted, but the caller has to know that its traces may be left.
#[test]
fn cleanup_without_its_checkpoint_is_an_error() {
    let dir = TempDir::new("content-no-checkpoint");
    let book = book();
    let mut store = store_with(&dir, &book, &policy(&book, &[200]));
    // Without a WAL SQLite has nothing to write back, as above.
    store
        .conn
        .execute_batch("PRAGMA journal_mode = DELETE")
        .unwrap();
    let answer = store.cleanup(|| Time(200), &CTX);
    assert!(matches!(answer, Err(Error::Checkpoint)), "{answer:?}");
    assert_eq!(store.text_revision(book.rev()).unwrap(), None);
}

#[test]
fn cleanup_is_read_back_with_every_outcome() {
    let dir = TempDir::new("content-outcomes");
    let book = book();
    let store = store_with(&dir, &book, &policy(&book, &[]));
    for (number, outcome) in [
        (1, PolicyDecision::DenyRule),
        (2, PolicyDecision::DenyRevoked),
        (3, PolicyDecision::Unknown),
    ] {
        for event in [5, 6] {
            raw(&store, &insert_cleanup(event, &book.rev().0.0, number)).unwrap();
            let last = store.audit_records().unwrap().pop().unwrap();
            let cleanup = match last.event {
                AuditEvent::Cleanup(cleanup) if event == 5 => cleanup,
                AuditEvent::UnitsCleanup(cleanup) if event == 6 => cleanup,
                other => panic!("{other:?}"),
            };
            assert_eq!((cleanup.obj, cleanup.outcome), (book.rev(), outcome));
        }
    }
}

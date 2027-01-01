// SPDX-License-Identifier: MPL-2.0
//! The saved units (docs/specs/quote-path.md «Цитата», «Хранение»): when a unit is saved,
//! what replaces and deletes it, what the schema of the migration 0004 keeps.

use idris_codec::object_address;
use idris_core::{Digest, Lang, Op, Time};
use idris_evidence_core::{Effect, Pat, Policy, PolicyDecision};
use idris_package::Package;

use super::common::{CTX, DELTA, FOREVER, TempDir, leaves_a_trace, rule, with_rules};
use super::content::{at, blob, damage, import, insert_cleanup, publish};
use super::request::{RUSSIAN, acquired, add_key, count, place, rqid, store_with, text};
use super::{raw, refused_by, refuses_values};
use crate::*;

/// A signed unit of the tests: the store does not look into it.
pub(super) struct Signed {
    su: Vec<u8>,
    signature: [u8; 64],
    manifest: Vec<u8>,
}

pub(super) fn signed(name: &str) -> Signed {
    let long = |what: &str| format!("{what} {name}, longer than one piece of a trace. ").repeat(4);
    Signed {
        su: long("the unit").into_bytes(),
        signature: [name.as_bytes()[0]; 64],
        manifest: long("the manifest").into_bytes(),
    }
}

pub(super) fn save(
    store: &mut Store,
    t: u64,
    rqid: Digest,
    signed: &Signed,
) -> Result<Option<PolicyDecision>, Error> {
    let unit = NewUnit {
        su: &signed.su,
        signature: &signed.signature,
        manifest: &signed.manifest,
    };
    store.save_unit(|| Time(t), rqid, &unit)
}

fn stored(store: &mut Store, rqid: Digest) -> Result<Option<StoredUnit>, Error> {
    let t = store.watermark().unwrap().unwrap();
    store.begin(|| t).unwrap().stored_unit(rqid)
}

pub(super) fn unit_of(signed: &Signed) -> StoredUnit {
    StoredUnit {
        address: object_address(&signed.su),
        su: signed.su.clone(),
        signature: signed.signature,
    }
}

/// Π of the requests from `iss` on with a rule about cache of `book` until `until`.
fn policy(iss: u64, book: &Package, cache: Effect, until: u64) -> Policy {
    let mut policy = super::request::policy(iss, book, Some(Effect::Allow));
    policy
        .rules
        .push(rule(9, cache, Op::Cache, book.rev(), until));
    policy
}

/// A database with `book` under a Π that allows cache for ever, and the requests 1 of the
/// place 0 + 3 and 2 of the place 4 + 3.
fn store_with_requests(dir: &TempDir, book: &Package) -> Store {
    let mut store = store_with(dir, book);
    acquired(&mut store, place(book, 0, 3), 1);
    acquired(&mut store, place(book, 4, 3), 2);
    publish(&mut store, 101, &policy(101, book, Effect::Allow, FOREVER));
    store
}

#[test]
fn stored_request_is_read_by_its_number() {
    let dir = TempDir::new("unit-request");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    let here = place(&book, 4, 3);
    let answer = store.request(|| Time(101), &here, true, Lang(7), rqid(3));
    assert!(matches!(answer, Ok(Requested::Stored { .. })));
    let tr = store.begin(|| Time(101)).unwrap();
    let request = |place, fb, loc| Some(StoredRequest { place, fb, loc });
    assert_eq!(
        tr.stored_request(rqid(2)).unwrap(),
        request(here, false, RUSSIAN)
    );
    assert_eq!(
        tr.stored_request(rqid(3)).unwrap(),
        request(here, true, Lang(7))
    );
    assert_eq!(tr.stored_request(rqid(4)).unwrap(), None);
}

#[test]
fn unit_is_saved_with_the_decision_about_cache_and_its_execution() {
    let dir = TempDir::new("unit-save");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    let before = store.audit_records().unwrap().len();
    let one = signed("one");
    assert_eq!(stored(&mut store, rqid(1)).unwrap(), None);
    assert_eq!(
        save(&mut store, 102, rqid(1), &one).unwrap(),
        Some(PolicyDecision::Allow)
    );
    assert_eq!(stored(&mut store, rqid(1)).unwrap(), Some(unit_of(&one)));
    assert_eq!(stored(&mut store, rqid(2)).unwrap(), None);
    let (kid, manifest): (Vec<u8>, Vec<u8>) = store
        .conn
        .query_row("SELECT kid, manifest FROM release_unit", [], |r| {
            Ok((r.get(0)?, r.get(1)?))
        })
        .unwrap();
    assert_eq!(kid, object_address(&one.manifest).0);
    assert_eq!(manifest, one.manifest);

    let ctx = store.begin(|| Time(102)).unwrap().context().unwrap();
    let log = store.audit_records().unwrap();
    let [decide, exec] = &log[before..] else {
        panic!("{log:?}");
    };
    let AuditEvent::Decide { id, decision } = decide.event else {
        panic!("{decide:?}");
    };
    assert_eq!(
        (decision.op, decision.ctx, decision.obj),
        (Op::Cache, ctx, book.rev())
    );
    assert_eq!(
        exec.event,
        AuditEvent::Exec(Execution {
            decision: id,
            ctx,
            op: Op::Cache,
            obj: book.rev(),
            ppid: decision.ppid,
            shown: Shown::Unit(object_address(&one.su)),
        })
    );
}

#[test]
fn next_release_of_a_request_replaces_its_unit_only() {
    let dir = TempDir::new("unit-replace");
    let mut store = store_with_requests(&dir, &text("one two"));
    let [one, two, next] = ["one", "two", "next"].map(signed);
    save(&mut store, 102, rqid(1), &one).unwrap();
    save(&mut store, 102, rqid(2), &two).unwrap();
    save(&mut store, 103, rqid(1), &next).unwrap();
    assert_eq!(stored(&mut store, rqid(1)).unwrap(), Some(unit_of(&next)));
    assert_eq!(stored(&mut store, rqid(2)).unwrap(), Some(unit_of(&two)));
    let manifest: Vec<u8> = store
        .conn
        .query_row(
            &format!(
                "SELECT manifest FROM release_unit WHERE kid = {}",
                blob(&object_address(&next.manifest).0)
            ),
            [],
            |r| r.get(0),
        )
        .unwrap();
    assert_eq!(manifest, next.manifest);
}

#[test]
fn unit_is_not_saved_unless_cur_allows_cache() {
    let book = text("one two");
    let deny = policy(102, &book, Effect::Deny, FOREVER);
    let ended = policy(102, &book, Effect::Allow, 102);
    for (cur, outcome) in [
        (deny, PolicyDecision::DenyRule),
        (ended, PolicyDecision::Unknown),
    ] {
        let dir = TempDir::new("unit-refused");
        let mut store = store_with_requests(&dir, &book);
        publish(&mut store, 102, &cur);
        let before = store.audit_records().unwrap().len();
        let answer = save(&mut store, 102, rqid(1), &signed("one")).unwrap();
        assert_eq!(answer, Some(outcome));
        assert_eq!(count(&store, "release_unit"), 0);
        // The refusal is recorded, and nothing is executed.
        let log = store.audit_records().unwrap();
        let [record] = &log[before..] else {
            panic!("{log:?}");
        };
        assert!(
            matches!(record.event, AuditEvent::Decide { decision, .. } if decision.outcome == outcome)
        );
    }
}

#[test]
fn former_unit_stays_if_cur_does_not_allow_cache_of_the_next_one() {
    let dir = TempDir::new("unit-former");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    let [one, next] = ["one", "next"].map(signed);
    save(&mut store, 102, rqid(1), &one).unwrap();
    publish(&mut store, 103, &policy(103, &book, Effect::Deny, FOREVER));
    let answer = save(&mut store, 103, rqid(1), &next).unwrap();
    assert_eq!(answer, Some(PolicyDecision::DenyRule));
    assert_eq!(stored(&mut store, rqid(1)).unwrap(), Some(unit_of(&one)));
}

#[test]
fn unit_is_not_saved_and_nothing_is_recorded_without_its_request_or_a_moment_of_cur() {
    let dir = TempDir::new("unit-nothing");
    let mut store = store_with_requests(&dir, &text("one two"));
    let log = store.audit_records().unwrap();
    let one = signed("one");
    assert_eq!(save(&mut store, 102, rqid(7), &one).unwrap(), None);
    let ended = 101 + super::common::DELTA;
    assert!(matches!(
        save(&mut store, ended, rqid(1), &one),
        Err(Error::NotFresh)
    ));
    assert!(matches!(
        save(&mut store, 100, rqid(1), &one),
        Err(Error::ClockBehindWatermark)
    ));
    assert_eq!(count(&store, "release_unit"), 0);
    assert_eq!(store.audit_records().unwrap(), log);
    assert_eq!(store.watermark().unwrap(), Some(Time(101)));
}

#[test]
fn damaged_unit_is_not_read() {
    for set in ["su = x'00'", "unit = zeroblob(32)"] {
        let dir = TempDir::new("unit-damaged");
        let mut store = store_with_requests(&dir, &text("one two"));
        save(&mut store, 102, rqid(1), &signed("one")).unwrap();
        damage(&store, "release_unit", set);
        let answer = stored(&mut store, rqid(1));
        assert!(matches!(answer, Err(Error::Corrupt("unit"))), "{answer:?}");
    }
}

#[test]
fn new_key_deletes_the_units_with_their_requests() {
    let dir = TempDir::new("unit-key");
    let mut store = store_with_requests(&dir, &text("one two"));
    save(&mut store, 102, rqid(1), &signed("one")).unwrap();
    add_key(&mut store, 103, [6; 32]);
    assert_eq!(
        (
            count(&store, "release_unit"),
            count(&store, "quote_request")
        ),
        (0, 0)
    );
}

/// Whether the files of the database have a piece of the unit or of its manifest.
fn trace(dir: &TempDir, signed: &Signed) -> bool {
    leaves_a_trace(&dir.db(), &signed.su) || leaves_a_trace(&dir.db(), &signed.manifest)
}

#[test]
fn cleanup_of_a_text_deletes_its_units_and_their_traces() {
    let dir = TempDir::new("unit-cleanup-text");
    let [book, kept] = ["one two", "six ten"].map(text);
    let mut store = store_with_requests(&dir, &book);
    let mut both = policy(102, &book, Effect::Allow, FOREVER);
    for (rid, op) in [(20, Op::Storage), (21, Op::Acquisition), (22, Op::Cache)] {
        both.rules
            .push(rule(rid, Effect::Allow, op, kept.rev(), FOREVER));
    }
    both.rvo = vec![(book.rev(), Time(200))];
    publish(&mut store, 102, &both);
    import(&mut store, 102, &kept).unwrap();
    let answer = store.request(|| Time(102), &place(&kept, 0, 3), false, RUSSIAN, rqid(3));
    assert!(matches!(answer, Ok(Requested::Stored { .. })));
    let [one, other] = ["one", "other"].map(signed);
    save(&mut store, 102, rqid(1), &one).unwrap();
    save(&mut store, 102, rqid(3), &other).unwrap();

    let first = store.cleanup(|| Time(102), &CTX).unwrap();
    let next = Some(Time(200));
    assert_eq!(
        first,
        (Cleaned {
            next,
            deleted: false
        })
    );
    assert_eq!(count(&store, "release_unit"), 2);
    let second = store.cleanup(|| Time(200), &CTX).unwrap();
    assert_eq!(
        second,
        (Cleaned {
            next: None,
            deleted: true
        })
    );
    assert_eq!(stored(&mut store, rqid(3)).unwrap(), Some(unit_of(&other)));
    assert_eq!(count(&store, "release_unit"), 1);
    assert!(!trace(&dir, &one));
    let last = store.audit_records().unwrap().pop().unwrap();
    assert!(matches!(last.event, AuditEvent::Cleanup(c) if c.obj == book.rev()));
}

#[test]
fn cleanup_deletes_only_the_units_if_storage_is_allowed_and_cache_is_not() {
    let dir = TempDir::new("unit-cleanup-units");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    let one = signed("one");
    let first = signed("first");
    save(&mut store, 102, rqid(1), &first).unwrap();
    save(&mut store, 102, rqid(1), &one).unwrap();
    save(&mut store, 102, rqid(2), &signed("two")).unwrap();
    publish(&mut store, 103, &policy(103, &book, Effect::Allow, 200));
    let cleaned = store.cleanup(|| Time(199), &CTX).unwrap();
    // The end of the rule about cache is a change ahead, too.
    let next = Some(Time(200));
    assert_eq!(
        cleaned,
        (Cleaned {
            next,
            deleted: false
        })
    );
    assert_eq!(count(&store, "release_unit"), 2);

    let log = store.audit_records().unwrap().len();
    let cleaned = store.cleanup(|| Time(200), &CTX).unwrap();
    assert_eq!(
        cleaned,
        (Cleaned {
            next: None,
            deleted: true
        })
    );
    assert_eq!(count(&store, "release_unit"), 0);
    assert_eq!(
        (count(&store, "entry"), count(&store, "quote_request")),
        (2, 2)
    );
    assert!(store.text_revision(book.rev()).unwrap().is_some());
    assert!(!trace(&dir, &one) && !trace(&dir, &first));
    let ppid = store.current_policy().unwrap().unwrap().pid;
    let records = store.audit_records().unwrap();
    let [record] = &records[log..] else {
        panic!("{records:?}");
    };
    assert_eq!(
        record.event,
        AuditEvent::UnitsCleanup(Cleanup {
            ctx: CTX,
            obj: book.rev(),
            ppid,
            outcome: PolicyDecision::Unknown,
        })
    );

    // Without units there is nothing to delete and to record.
    let cleaned = store.cleanup(|| Time(201), &CTX).unwrap();
    assert_eq!(
        cleaned,
        (Cleaned {
            next: None,
            deleted: false
        })
    );
    assert_eq!(store.audit_records().unwrap(), records);
}

/// After the first key the user has a subject, and a rule may be about it alone.
#[test]
fn cleanup_decides_and_records_in_the_context_of_the_user() {
    let dir = TempDir::new("unit-cleanup-context");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    save(&mut store, 102, rqid(1), &signed("one")).unwrap();
    let ctx = store.begin(|| Time(102)).unwrap().context().unwrap();
    assert_ne!(ctx, CTX);
    for (t, op) in [(103, Op::Cache), (104, Op::Storage)] {
        let mut denied = policy(t, &book, Effect::Allow, FOREVER);
        let mut deny = rule(20, Effect::Deny, op, book.rev(), FOREVER);
        deny.subj = Pat::OneOf(vec![ctx.subj]);
        denied.rules.push(deny);
        publish(&mut store, t, &denied);
        assert!(!store.cleanup(|| Time(t), &CTX).unwrap().deleted);
        assert!(store.cleanup(|| Time(t), &ctx).unwrap().deleted);
        let cleanup = Cleanup {
            ctx,
            obj: book.rev(),
            ppid: store.current_policy().unwrap().unwrap().pid,
            outcome: PolicyDecision::DenyRule,
        };
        let expected = if op == Op::Cache {
            AuditEvent::UnitsCleanup(cleanup)
        } else {
            AuditEvent::Cleanup(cleanup)
        };
        let last = store.audit_records().unwrap().pop().unwrap();
        assert_eq!(last.event, expected);
    }
}

/// The units go with the text, so the refusal of cache has no record of its own.
#[test]
fn text_deleted_with_its_units_has_the_one_record_of_its_cleanup() {
    let dir = TempDir::new("unit-cleanup-record");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    save(&mut store, 102, rqid(1), &signed("one")).unwrap();
    let mut revoked = policy(103, &book, Effect::Allow, FOREVER);
    revoked.rvo = vec![(book.rev(), Time(103))];
    publish(&mut store, 103, &revoked);
    let before = store.audit_records().unwrap().len();
    store.cleanup(|| Time(103), &CTX).unwrap();
    assert_eq!(count(&store, "release_unit"), 0);
    let ppid = store.current_policy().unwrap().unwrap().pid;
    let cleanup = Cleanup {
        ctx: CTX,
        obj: book.rev(),
        ppid,
        outcome: PolicyDecision::DenyRevoked,
    };
    let log = store.audit_records().unwrap();
    let events: Vec<_> = log[before..].iter().map(|record| record.event).collect();
    assert_eq!(events, [AuditEvent::Cleanup(cleanup)]);
}

/// docs/specs/book-package.md «Очистка»: the end of a policy by itself deletes nothing.
#[test]
fn policy_that_has_ended_deletes_units_only_by_its_changes() {
    let dir = TempDir::new("unit-cleanup-ended");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    let until = 102 + 2 * DELTA;
    publish(&mut store, 102, &policy(102, &book, Effect::Allow, until));
    save(&mut store, 102, rqid(1), &signed("one")).unwrap();
    for (t, next, deleted) in [(102 + DELTA, Some(Time(until)), false), (until, None, true)] {
        let cleaned = store.cleanup(|| Time(t), &CTX).unwrap();
        assert_eq!(cleaned, (Cleaned { next, deleted }), "{t}");
        assert_eq!(count(&store, "release_unit"), i64::from(!deleted));
    }
}

/// The PDF looks like one without a text, but no text was deleted.
#[test]
fn damaged_source_of_a_text_does_not_stop_the_cleanup_of_its_units() {
    let dir = TempDir::new("unit-damaged-source");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    save(&mut store, 102, rqid(1), &signed("one")).unwrap();
    publish(&mut store, 103, &policy(103, &book, Effect::Deny, FOREVER));
    let other = format!("obj = {}", blob(&[9; 32]));
    damage(&store, "text_revision", &other);
    assert!(store.cleanup(|| Time(103), &CTX).unwrap().deleted);
    assert_eq!(count(&store, "release_unit"), 0);
    assert!(store.facsimile_revision(book.fac()).unwrap().is_some());
}

/// Π from `iss` on that allows storage and acquisition of both `books`, and cache of `cached`.
fn policy_of_two(iss: u64, books: &[Package; 2], cached: &[&Package]) -> Policy {
    let kept = books
        .iter()
        .flat_map(|book| [Op::Storage, Op::Acquisition].map(|op| (op, book)));
    let allowed = kept.chain(cached.iter().map(|book| (Op::Cache, *book)));
    let rules = (1..).zip(allowed);
    let rules = rules.map(|(rid, (op, book))| rule(rid, Effect::Allow, op, book.rev(), FOREVER));
    with_rules(iss, DELTA, rules.collect())
}

/// A database with both `books`, cache of both allowed, the requests 1 of the first and 2 of
/// the second.
fn store_with_two(dir: &TempDir, books: &[Package; 2]) -> Store {
    let mut store = store_with(dir, &books[0]);
    let policy = policy_of_two(101, books, &[&books[0], &books[1]]);
    publish(&mut store, 101, &policy);
    import(&mut store, 101, &books[1]).unwrap();
    for (n, book) in (1..).zip(books) {
        let answer = store.request(|| Time(101), &place(book, 0, 3), false, RUSSIAN, rqid(n));
        assert!(matches!(answer, Ok(Requested::Stored { .. })));
    }
    store
}

#[test]
fn text_without_units_has_no_cleanup_of_them_though_another_text_has_some() {
    let dir = TempDir::new("unit-cleanup-other");
    let books = ["one two", "six ten"].map(text);
    let mut store = store_with_two(&dir, &books);
    save(&mut store, 102, rqid(2), &signed("two")).unwrap();
    publish(&mut store, 103, &policy_of_two(103, &books, &[&books[1]]));
    let log = store.audit_records().unwrap();
    let cleaned = store.cleanup(|| Time(103), &CTX).unwrap();
    assert!(!cleaned.deleted);
    assert_eq!(store.audit_records().unwrap(), log);
    assert_eq!(count(&store, "release_unit"), 1);
}

#[test]
fn one_cleanup_deletes_the_units_of_every_text_whose_cache_is_refused() {
    let dir = TempDir::new("unit-cleanup-every");
    let books = ["one two", "six ten"].map(text);
    let mut store = store_with_two(&dir, &books);
    for (n, name) in [(1, "one"), (2, "two")] {
        save(&mut store, 102, rqid(n), &signed(name)).unwrap();
    }
    publish(&mut store, 103, &policy_of_two(103, &books, &[]));
    let before = store.audit_records().unwrap().len();
    assert!(store.cleanup(|| Time(103), &CTX).unwrap().deleted);
    assert_eq!(count(&store, "release_unit"), 0);
    let log = store.audit_records().unwrap();
    let recorded = log[before..].iter().map(|record| match record.event {
        AuditEvent::UnitsCleanup(cleanup) => cleanup.obj,
        other => panic!("{other:?}"),
    });
    let mut recorded: Vec<_> = recorded.collect();
    let mut expected = books.each_ref().map(Package::rev);
    recorded.sort();
    expected.sort();
    assert_eq!(recorded, expected);
}

/// A unit may be saved between two cleanups, so the end of a right that has not begun counts.
#[test]
fn next_cleanup_knows_the_changes_of_cache_before_there_are_units() {
    let dir = TempDir::new("unit-cleanup-next");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    let mut later = policy(102, &book, Effect::Allow, 300);
    later.rules.last_mut().unwrap().from = Time(200);
    publish(&mut store, 102, &later);
    for (t, next) in [(102, Some(200)), (200, Some(300)), (300, None)] {
        let cleaned = store.cleanup(|| Time(t), &CTX).unwrap();
        let next = next.map(Time);
        assert_eq!(
            cleaned,
            (Cleaned {
                next,
                deleted: false
            }),
            "{t}"
        );
    }
}

/// The columns of a unit of the request `n` with this address and an invented rest.
fn insert_unit(verb: &str, n: u8, address: u8) -> String {
    let (rqid, address) = (blob(&[n; 32]), blob(&[address; 32]));
    format!(
        "{verb} INTO release_unit (rqid, unit, su, signature, kid, manifest) \
         VALUES ({rqid}, {address}, x'00', zeroblob(64), zeroblob(32), x'00')"
    )
}

/// A decision about `op` with `book` and its execution for the unit with this address, and
/// no unit.
fn execute(store: &mut Store, book: &Package, t: u64, op: Op, address: u8) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    let decision = tr.decide(op, &CTX, book.rev()).unwrap();
    let shown = Shown::Unit(Digest([address; 32]));
    tr.execute_allowed(&decision, shown).unwrap();
    tr.commit().unwrap();
}

/// What the insert of a new unit and the change of a stored one have in common.
#[test]
fn schema_takes_a_unit_only_with_the_execution_of_its_cache() {
    let [book, other] = ["one two", "six ten"].map(text);
    for replaced in [false, true] {
        let dir = TempDir::new("unit-allowed");
        let mut store = store_with_requests(&dir, &book);
        let policy = |iss| {
            let mut policy = policy(iss, &book, Effect::Allow, FOREVER);
            policy
                .rules
                .push(rule(20, Effect::Allow, Op::Cache, other.rev(), FOREVER));
            policy
        };
        publish(&mut store, 102, &policy(102));
        if replaced {
            save(&mut store, 102, rqid(1), &signed("one")).unwrap();
        }
        let take = |store: &Store| {
            let update = format!("UPDATE release_unit SET unit = {}", blob(&[7; 32]));
            let insert = insert_unit("INSERT", 1, 7);
            raw(store, if replaced { &update } else { &insert })
        };
        refused_by(take(&store), "idris:content");
        execute(&mut store, &book, 102, Op::Storage, 7);
        refused_by(take(&store), "idris:content");
        execute(&mut store, &book, 102, Op::Cache, 8);
        refused_by(take(&store), "idris:content");
        execute(&mut store, &other, 102, Op::Cache, 7);
        refused_by(take(&store), "idris:content");
        execute(&mut store, &book, 102, Op::Cache, 7);
        at(&mut store, 103);
        refused_by(take(&store), "idris:content");
        execute(&mut store, &book, 103, Op::Cache, 7);
        publish(&mut store, 103, &policy(103));
        refused_by(take(&store), "idris:content");
        execute(&mut store, &book, 103, Op::Cache, 7);
        if replaced {
            let moved = format!("UPDATE release_unit SET rqid = {}", blob(&[2; 32]));
            let moved = format!("{moved}, unit = {}", blob(&[7; 32]));
            refused_by(raw(&store, &moved), "idris:content");
        }
        assert_eq!(take(&store).unwrap(), 1);
    }
}

#[test]
fn schema_deletes_a_unit_only_for_its_reason() {
    let dir = TempDir::new("unit-delete");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    save(&mut store, 102, rqid(1), &signed("one")).unwrap();
    let delete = |store: &Store| raw(store, "DELETE FROM release_unit");
    let units_cleanup = |store: &Store, rev: &[u8]| raw(store, &insert_cleanup(6, rev, 1)).unwrap();
    refused_by(delete(&store), "idris:content");
    units_cleanup(&store, &[7; 32]);
    refused_by(delete(&store), "idris:content");
    units_cleanup(&store, &book.rev().0.0);
    at(&mut store, 103);
    refused_by(delete(&store), "idris:content");
    units_cleanup(&store, &book.rev().0.0);
    publish(&mut store, 103, &policy(103, &book, Effect::Allow, FOREVER));
    refused_by(delete(&store), "idris:content");
    // The cleanup of the units is no reason to delete a request or an Entry.
    units_cleanup(&store, &book.rev().0.0);
    for table in ["quote_request", "entry"] {
        refused_by(
            raw(&store, &format!("DELETE FROM {table}")),
            "idris:content",
        );
    }
    assert_eq!(delete(&store).unwrap(), 1);

    // The cleanup of the text and a new key are reasons as well.
    save(&mut store, 103, rqid(1), &signed("one")).unwrap();
    at(&mut store, 104);
    refused_by(delete(&store), "idris:content");
    raw(&store, &insert_cleanup(5, &book.rev().0.0, 1)).unwrap();
    assert_eq!(delete(&store).unwrap(), 1);
    save(&mut store, 105, rqid(1), &signed("one")).unwrap();
    raw(&store, &super::insert_key(1, 105)).unwrap();
    assert_eq!(delete(&store).unwrap(), 1);
}

#[test]
fn schema_keeps_a_unit_with_its_request() {
    let dir = TempDir::new("unit-reference");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    execute(&mut store, &book, 102, Op::Cache, 7);
    // The trigger cannot tell the revision of a request that is not there.
    refused_by(raw(&store, &insert_unit("INSERT", 9, 7)), "idris:content");
    raw(&store, &insert_unit("INSERT", 1, 7)).unwrap();
    raw(&store, &insert_cleanup(5, &book.rev().0.0, 1)).unwrap();
    let e = raw(&store, "DELETE FROM quote_request").unwrap_err();
    assert!(
        e.to_string().contains("FOREIGN KEY constraint failed"),
        "{e}"
    );
}

/// The address of a unit is that of the execution, which has a width of its own.
#[test]
fn schema_holds_only_whole_values_of_a_unit() {
    let dir = TempDir::new("unit-width");
    let book = text("one two");
    let mut store = store_with_requests(&dir, &book);
    execute(&mut store, &book, 102, Op::Cache, 7);
    let whole = insert_unit("INSERT", 1, 7);
    for (value, wrong) in [
        ("zeroblob(64)", ["zeroblob(63)", "zeroblob(65)", "NULL"]),
        ("zeroblob(32)", ["zeroblob(31)", "zeroblob(33)", "NULL"]),
    ] {
        refuses_values(&store, &whole, value, &wrong);
    }
    assert_eq!(raw(&store, &whole).unwrap(), 1);
}

/// The checks of a unit look for a record of this moment in a log that only grows.
#[test]
fn audit_log_is_searched_by_the_moment() {
    let dir = TempDir::new("unit-plan");
    let store = Store::open(&dir.db()).unwrap();
    let plan: Vec<String> = store
        .conn
        .prepare(
            "EXPLAIN QUERY PLAN SELECT 1 FROM audit_log \
             WHERE event = 3 AND t = (SELECT t FROM watermark)",
        )
        .unwrap()
        .query_map([], |r| r.get(3))
        .unwrap()
        .collect::<Result<_, _>>()
        .unwrap();
    assert!(plan[0].starts_with("SEARCH audit_log USING"), "{plan:?}");
}

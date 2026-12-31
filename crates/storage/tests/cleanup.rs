// SPDX-License-Identifier: MPL-2.0
//! The cleanup against docs/specs/book-package.md «Очистка» and its examples. What needs
//! damaged bytes, a stopped process or a checkpoint that fails is in src/tests/content.rs.

mod common;

use common::{
    CTX, DELTA, EPS, FOREVER, TempDir, leaves_a_trace, package, pair, pid, storage_policy,
};
use idris_codec::write_policy;
use idris_core::{Context, Op, PurpId, RevId, RuleId, Time};
use idris_evidence_core::{Effect, Pat, Policy, PolicyDecision, Rule, pep_answer};
use idris_package::Package;
use idris_storage::{AuditEvent, Cleanup, Error, Import, Store};

fn publish(store: &mut Store, t: u64, policy: &Policy) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    tr.publish_policy(&write_policy(policy), EPS).unwrap();
    tr.commit().unwrap();
}

/// A new database with `policy` published at its iss and `packages` imported right then.
fn with_packages(dir: &TempDir, policy: &Policy, packages: &[&Package]) -> Store {
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, policy.iss.0, policy);
    for package in packages {
        let answer = store.import_package(|| policy.iss, &CTX, package).unwrap();
        assert_eq!(answer, Import::Imported);
    }
    store
}

fn cleanup(store: &mut Store, t: u64) -> Option<u64> {
    let cleaned = store.cleanup(|| Time(t), &CTX).unwrap();
    cleaned.next.map(|next| next.0)
}

fn has_text(store: &Store, package: &Package) -> bool {
    store.text_revision(package.rev()).unwrap().is_some()
}

fn has_pdf(store: &Store, package: &Package) -> bool {
    store.facsimile_revision(package.fac()).unwrap().is_some()
}

fn book(pdf: &[u8], text: &str) -> Package {
    package("a", pdf, text, &[(0, 4)])
}

/// The record of the last deletion.
fn last_cleanup(store: &Store) -> (Time, Cleanup) {
    let last = *store.audit_records().unwrap().last().unwrap();
    match last.event {
        AuditEvent::Cleanup(cleanup) => (last.t, cleanup),
        other => panic!("{other:?}"),
    }
}

#[test]
fn revoked_text_and_its_pdf_are_deleted_and_the_rest_stays() {
    let dir = TempDir::new("cleanup-revoked");
    let pair = pair();
    let texts = [(pair.rev(), FOREVER)];
    let mut store = with_packages(&dir, &storage_policy(100, DELTA, &texts, &[]), &[&pair]);
    assert_eq!(cleanup(&mut store, 150), None);
    assert!(has_text(&store, &pair) && has_pdf(&store, &pair));
    assert_eq!(store.audit_records().unwrap().len(), 3);
    assert!(leaves_a_trace(&dir.db(), pair.text().as_bytes()));
    assert!(leaves_a_trace(&dir.db(), pair.pdf()));

    let revoking = storage_policy(200, DELTA, &texts, &[(pair.rev(), 200)]);
    publish(&mut store, 200, &revoking);
    assert_eq!(cleanup(&mut store, 201), None);
    assert!(!has_text(&store, &pair) && !has_pdf(&store, &pair));
    assert!(!leaves_a_trace(&dir.db(), pair.text().as_bytes()));
    assert!(!leaves_a_trace(&dir.db(), pair.pdf()));
    let expected = Cleanup {
        ctx: CTX,
        obj: pair.rev(),
        ppid: pid(&write_policy(&revoking)),
        outcome: PolicyDecision::DenyRevoked,
    };
    assert_eq!(last_cleanup(&store), (Time(201), expected));
    let anchors = store.anchors(pair.rev()).unwrap();
    assert_eq!(anchors.len(), 27);
    assert!(store.package_manifest(pair.digest()).unwrap().is_some());
    for obj in [pair.rev().0, pair.fac().0, anchors[0].aid.0] {
        assert_eq!(store.provenance(obj).unwrap().len(), 1);
    }

    // Nothing is left to delete, so nothing is recorded.
    let log = store.audit_records().unwrap();
    assert_eq!(cleanup(&mut store, 202), None);
    assert_eq!(store.audit_records().unwrap(), log);

    // The right comes back with a new policy, the content with the next import.
    publish(&mut store, 300, &storage_policy(300, DELTA, &texts, &[]));
    let mut import = |t| store.import_package(|| Time(t), &CTX, &pair).unwrap();
    assert_eq!(import(301), Import::Imported);
    assert_eq!(import(302), Import::Present);
    assert!(has_text(&store, &pair) && has_pdf(&store, &pair));
    assert_eq!(store.anchors(pair.rev()).unwrap(), anchors);
    assert_eq!(store.provenance(pair.rev().0).unwrap().len(), 1);
}

#[test]
fn text_is_deleted_at_the_end_of_its_rule() {
    let dir = TempDir::new("cleanup-until");
    let book = book(b"pdf", "text");
    let policy = storage_policy(100, DELTA, &[(book.rev(), 1000)], &[]);
    let mut store = with_packages(&dir, &policy, &[&book]);
    assert_eq!(cleanup(&mut store, 100), Some(1000));
    assert_eq!(cleanup(&mut store, 999), Some(1000));
    assert!(has_text(&store, &book));
    assert_eq!(cleanup(&mut store, 1000), None);
    assert!(!has_text(&store, &book) && !has_pdf(&store, &book));
    assert_eq!(last_cleanup(&store).1.outcome, PolicyDecision::Unknown);
}

/// That the right comes back at 500 is no reason to keep the text, nor to clean up then: no
/// text is left.
#[test]
fn text_is_deleted_by_a_deny_and_while_its_rule_has_not_begun() {
    let book = book(b"pdf", "text");
    let texts = [(book.rev(), FOREVER)];
    let mut deny = storage_policy(200, DELTA, &texts, &[]);
    let mut later = deny.clone();
    deny.rules.push(Rule {
        rid: RuleId(2),
        eff: Effect::Deny,
        until: Time(500),
        ..deny.rules[0].clone()
    });
    later.rules[0].from = Time(500);
    for (policy, outcome) in [
        (deny, PolicyDecision::DenyRule),
        (later, PolicyDecision::Unknown),
    ] {
        let dir = TempDir::new("cleanup-not-allowed");
        let mut store = with_packages(&dir, &storage_policy(100, DELTA, &texts, &[]), &[&book]);
        publish(&mut store, 200, &policy);
        assert_eq!(cleanup(&mut store, 200), None);
        assert!(!has_text(&store, &book) && !has_pdf(&store, &book));
        assert_eq!(last_cleanup(&store).1.outcome, outcome);
    }
}

/// The end of the policy closes the display, not the store; the changes that the policy
/// names still come at their moments. The days are those of the examples.
#[test]
fn policy_that_has_ended_deletes_only_by_its_changes() {
    const DAY: u64 = 24 * 60 * 60 * 1000;
    let book = book(b"pdf", "text");
    let texts = [(book.rev(), FOREVER)];

    let dir = TempDir::new("cleanup-ended");
    let mut store = with_packages(&dir, &storage_policy(DAY, 30 * DAY, &texts, &[]), &[&book]);
    for day in [1, 31, 400] {
        assert_eq!(cleanup(&mut store, day * DAY), None);
        assert!(has_text(&store, &book));
    }

    let dir = TempDir::new("cleanup-ended-revoked");
    let policy = storage_policy(DAY, 30 * DAY, &texts, &[(book.rev(), 36 * DAY)]);
    let mut store = with_packages(&dir, &policy, &[&book]);
    for t in [DAY, 31 * DAY, 36 * DAY - 1] {
        assert_eq!(cleanup(&mut store, t), Some(36 * DAY));
        assert!(has_text(&store, &book));
    }
    assert_eq!(cleanup(&mut store, 36 * DAY), None);
    assert!(!has_text(&store, &book));
}

/// So does one that is published but has not begun.
#[test]
fn policy_that_has_not_begun_deletes_by_its_revocations() {
    let dir = TempDir::new("cleanup-early");
    let (kept, gone) = (book(b"pdf 1", "text"), book(b"pdf 2", "text"));
    let texts = [(kept.rev(), FOREVER), (gone.rev(), FOREVER)];
    let policy = storage_policy(100, DELTA, &texts, &[]);
    let mut store = with_packages(&dir, &policy, &[&kept, &gone]);
    let next = storage_policy(5000, DELTA, &texts, &[(gone.rev(), 150)]);
    publish(&mut store, 200, &next);
    assert_eq!(cleanup(&mut store, 200), None);
    assert!(has_text(&store, &kept) && !has_text(&store, &gone));
}

#[test]
fn pdf_is_kept_while_one_of_its_texts_is_allowed() {
    let dir = TempDir::new("cleanup-shared");
    let (old, new) = (book(b"pdf", "old text"), book(b"pdf", "new text"));
    let other = book(b"another pdf", "old text");
    assert_eq!(old.fac(), new.fac());
    let texts = [&old, &new, &other].map(|b| (b.rev(), FOREVER));
    let policy = storage_policy(100, DELTA, &texts, &[(old.rev(), 200), (new.rev(), 300)]);
    let mut store = with_packages(&dir, &policy, &[&old, &new, &other]);
    assert_eq!(cleanup(&mut store, 100), Some(200));
    assert_eq!(cleanup(&mut store, 200), Some(300));
    assert!(!has_text(&store, &old) && has_text(&store, &new) && has_pdf(&store, &new));
    assert_eq!(cleanup(&mut store, 300), None);
    assert!(!has_text(&store, &new) && !has_pdf(&store, &new));
    assert!(has_text(&store, &other) && has_pdf(&store, &other));
}

#[test]
fn next_cleanup_is_at_the_first_change_of_any_text() {
    let books = [book(b"pdf", "one text"), book(b"pdf", "two text")];
    for (one, two) in [(1000, 2000), (2000, 1000)] {
        let dir = TempDir::new("cleanup-next");
        let texts = [(books[0].rev(), one), (books[1].rev(), two)];
        let policy = storage_policy(100, DELTA, &texts, &[]);
        let mut store = with_packages(&dir, &policy, &[&books[0], &books[1]]);
        assert_eq!(cleanup(&mut store, 100), Some(1000));
        assert_eq!(cleanup(&mut store, 1000), Some(2000));
        assert_eq!(cleanup(&mut store, 2000), None);
    }
}

#[test]
fn context_of_the_cleanup_is_the_one_that_is_decided() {
    let dir = TempDir::new("cleanup-context");
    let book = book(b"pdf", "text");
    let mut policy = storage_policy(100, DELTA, &[(book.rev(), FOREVER)], &[]);
    policy.rules[0].pur = Pat::OneOf(vec![CTX.pur]);
    let mut store = with_packages(&dir, &policy, &[&book]);
    cleanup(&mut store, 200);
    assert!(has_text(&store, &book));
    let ctx = Context {
        pur: PurpId(1),
        ..CTX
    };
    store.cleanup(|| Time(200), &ctx).unwrap();
    assert!(!has_text(&store, &book));
    assert_eq!(last_cleanup(&store).1.ctx, ctx);
}

#[test]
fn cleanup_is_a_transition_also_when_there_is_nothing_to_delete() {
    let dir = TempDir::new("cleanup-empty");
    let mut store = Store::open(&dir.db()).unwrap();
    assert_eq!(cleanup(&mut store, 100), None);
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    assert_eq!(store.audit_records().unwrap(), []);
    let behind = store.cleanup(|| Time(99), &CTX);
    assert!(matches!(behind, Err(Error::ClockBehindWatermark)));
}

/// Why the cleanup may ask a copy of Cur with the longest Δ: the outcome is the same, and
/// the lease is the same but for the end of the policy.
#[test]
fn longer_delta_changes_only_the_end_of_the_policy() {
    let rev = RevId(idris_core::Digest([7; 32]));
    let mut policy = storage_policy(100, 50, &[(rev, 180), (rev, 130)], &[(rev, 160)]);
    policy.rules[1].from = Time(120);
    policy.rvb.push((policy.rules[0].basis, Time(140)));
    let mut long = policy.clone();
    long.delta = FOREVER - 100;
    let mut changes = Vec::new();
    for t in 0..200 {
        let answer = |pi| pep_answer(pi, &CTX, rev, Op::Storage, Time(t));
        let (short, long) = (answer(&policy), answer(&long));
        assert_eq!(short.outcome, long.outcome, "at {t}");
        assert_eq!(short.lease, long.lease.min(Time(150)), "at {t}");
        assert!(long.lease > Time(t));
        changes.push(long.lease.0);
    }
    changes.dedup();
    assert_eq!(changes, [120, 130, 140, 160, 180, FOREVER]);
}

// SPDX-License-Identifier: MPL-2.0
//! ADR-0015, checks of #74: atomicity under a crash between steps, and one
//! core process per database. The test binary runs itself as a child core
//! process (the test `child`), which aborts in the middle of a transition.

use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};

use super::common::{DELTA, EPS, TempDir, policy, rev, rule, with_rules};
use crate::{
    AuditEvent, AuditRecord, Decision, DecisionId, Display, Error, Execution, Part, Shown, Store,
    Transition,
};
use idris_codec::{Object, write_policy};
use idris_core::{Context, Op, PurpId, SubjId, TerrId, Time};
use idris_evidence_core::Effect;

const CHILD: &str = "IDRIS_STORAGE_TEST_CHILD";

/// Π with iss 100 that allows to display a page of the revision 7.
fn cur() -> Object {
    let rules = (1..).zip([Op::Offline, Op::Storage]);
    let rules = rules.map(|(rid, op)| rule(rid, Effect::Allow, op, rev(7), 10_000));
    write_policy(&with_rules(100, DELTA, rules.collect()))
}

fn decide(tr: &mut Transition<'_>) -> (DecisionId, Decision) {
    let ctx = Context {
        subj: SubjId(1),
        ter: TerrId(0),
        pur: PurpId(1),
    };
    tr.decide(Op::Offline, &ctx, rev(7)).unwrap()
}

fn offline(tr: &mut Transition<'_>) {
    let (decision, d) = decide(tr);
    tr.execute(&Execution {
        decision,
        ctx: d.ctx,
        op: d.op,
        obj: d.obj,
        ppid: d.ppid,
        shown: Shown::Page(3),
    })
    .unwrap();
}

/// The child core process; without the variable it does nothing.
#[test]
fn child() {
    let Ok(spec) = std::env::var(CHILD) else {
        return;
    };
    let (scenario, db) = spec.split_once(':').unwrap();
    let db = Path::new(db);
    if scenario == "open" {
        std::process::exit(match Store::open(db) {
            Ok(_) => 0,
            Err(Error::Busy) => 3,
            Err(_) => 4,
        });
    }
    let mut store = Store::open(db).unwrap();
    if scenario == "show" {
        let page = Display::Source {
            content: (),
            rev: rev(7),
            part: Part::Page(3),
            limit: None,
        };
        let read = |_: &Transition<'_>| Ok::<_, Error>(page);
        let answer = store.show(|| Time(500), read, |(), _| std::process::abort());
        panic!("nothing is sent: {answer:?}");
    }
    let mut tr = store.begin(|| Time(500)).unwrap();
    match scenario {
        "publish" => tr.publish_policy(&policy(600, &[], &[]), EPS).unwrap(),
        "decide" => {
            decide(&mut tr);
        }
        "execute" => offline(&mut tr),
        "commit" => {
            offline(&mut tr);
            tr.commit().unwrap();
        }
        other => panic!("unknown scenario {other}"),
    }
    std::process::abort();
}

fn run_child(scenario: &str, db: &Path) -> ExitStatus {
    Command::new(std::env::current_exe().unwrap())
        .args([
            "tests::crash::child",
            "--exact",
            "--test-threads=1",
            "--nocapture",
        ])
        .env(CHILD, format!("{scenario}:{}", db.display()))
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap()
}

/// A database with p1 (iss 100) published at t = 100; closed.
fn prepared(name: &str) -> TempDir {
    let dir = TempDir::new(name);
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&cur(), EPS).unwrap();
    tr.commit().unwrap();
    dir
}

fn after_crash(scenario: &str) -> (TempDir, Store) {
    let dir = prepared(scenario);
    let status = run_child(scenario, &dir.db());
    assert!(!status.success(), "child did not crash: {status}");
    assert_eq!(status.code(), None, "child exited instead of aborting");
    let store = Store::open(&dir.db()).unwrap();
    (dir, store)
}

fn unchanged(store: &Store) {
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    assert_eq!(store.current_policy().unwrap().unwrap().iss, Time(100));
    assert_eq!(store.audit_records().unwrap().len(), 1);
}

#[test]
fn crash_inside_publication_leaves_cur() {
    let (_dir, mut store) = after_crash("publish");
    unchanged(&store);
    // The revision itself was not kept either: it can be published now.
    let mut tr = store.begin(|| Time(600)).unwrap();
    tr.publish_policy(&policy(600, &[], &[]), EPS).unwrap();
    tr.commit().unwrap();
}

#[test]
fn crash_after_decide_leaves_nothing() {
    let (_dir, store) = after_crash("decide");
    unchanged(&store);
}

#[test]
fn crash_between_execute_and_commit_leaves_nothing() {
    let (_dir, store) = after_crash("execute");
    unchanged(&store);
}

#[test]
fn crash_after_commit_keeps_decide_and_exec() {
    let (_dir, store) = after_crash("commit");
    assert_eq!(store.watermark().unwrap(), Some(Time(500)));
    assert_eq!(store.audit_records().unwrap().len(), 3);
}

#[test]
fn crash_while_the_content_is_sent_keeps_its_decisions_and_executions() {
    let (_dir, store) = after_crash("show");
    assert_eq!(store.watermark().unwrap(), Some(Time(500)));
    let log = store.audit_records().unwrap();
    let executed = |r: &&AuditRecord| matches!(r.event, AuditEvent::Exec(_));
    assert_eq!((log.len(), log.iter().filter(executed).count()), (5, 2));
}

#[test]
fn second_process_does_not_open_the_database() {
    let dir = prepared("second");
    let held = Store::open(&dir.db()).unwrap();
    assert_eq!(run_child("open", &dir.db()).code(), Some(3));
    drop(held);
    assert_eq!(run_child("open", &dir.db()).code(), Some(0));
}

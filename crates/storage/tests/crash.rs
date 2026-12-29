// SPDX-License-Identifier: MPL-2.0
//! ADR-0015, checks of #74: atomicity under a crash between steps, and one
//! core process per database. The test binary runs itself as a child core
//! process (the test `child`), which aborts in the middle of a transition.

mod common;

use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};

use common::{EPS, TempDir, pid, policy};
use idris_core::{Context, Digest, Op, PurpId, RevId, SubjId, TerrId, Time};
use idris_storage::{Decision, Error, Execution, Outcome, Shown, Store, Transition};

const CHILD: &str = "IDRIS_STORAGE_TEST_CHILD";

fn offline(tr: &mut Transition<'_>) {
    let ppid = pid(&policy(100, &[], &[]));
    let did = tr
        .decide(&Decision {
            op: Op::Offline,
            ctx: Context {
                subj: SubjId(1),
                ter: TerrId(0),
                pur: PurpId(1),
            },
            obj: RevId(Digest([7; 32])),
            ppid,
            outcome: Outcome::Allow,
            lease: Time(10_000),
        })
        .unwrap();
    tr.execute(&Execution {
        decision: did,
        ctx: Context {
            subj: SubjId(1),
            ter: TerrId(0),
            pur: PurpId(1),
        },
        op: Op::Offline,
        obj: RevId(Digest([7; 32])),
        ppid,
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
    let mut tr = store.begin(|| Time(500)).unwrap();
    match scenario {
        "publish" => tr.publish_policy(&policy(600, &[], &[]), EPS).unwrap(),
        "decide" => {
            tr.decide(&Decision {
                op: Op::Storage,
                ctx: Context {
                    subj: SubjId(1),
                    ter: TerrId(0),
                    pur: PurpId(0),
                },
                obj: RevId(Digest([7; 32])),
                ppid: pid(&policy(100, &[], &[])),
                outcome: Outcome::Allow,
                lease: Time(10_000),
            })
            .unwrap();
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
        .args(["child", "--exact", "--test-threads=1", "--nocapture"])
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
    tr.publish_policy(&policy(100, &[], &[]), EPS).unwrap();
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
fn second_process_does_not_open_the_database() {
    let dir = prepared("second");
    let held = Store::open(&dir.db()).unwrap();
    assert_eq!(run_child("open", &dir.db()).code(), Some(3));
    drop(held);
    assert_eq!(run_child("open", &dir.db()).code(), Some(0));
}

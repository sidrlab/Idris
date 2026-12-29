// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «AuditLog» and «Граница необратимого Exec»: Decide and Exec of a
//! protected operation in one transition; an execution needs an Allow
//! decision of the same operation and object under the same Cur.

mod common;

use common::{EPS, TempDir, pid, policy};
use idris_codec::Object;
use idris_core::{Context, Digest, Op, PolicyId, PurpId, RevId, SubjId, TerrId, Time};
use idris_storage::{AuditEvent, AuditRecord, Decision, Error, Execution, Outcome, Shown, Store};

const CTX: Context = Context {
    subj: SubjId(0xfedc_ba98_7654_3210),
    ter: TerrId(0),
    pur: PurpId(1),
};

fn rev(n: u8) -> RevId {
    RevId(Digest([n; 32]))
}

fn published(dir: &TempDir) -> (Store, Object) {
    let mut store = Store::open(&dir.db()).unwrap();
    let p1 = policy(100, &[], &[]);
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&p1, EPS).unwrap();
    tr.commit().unwrap();
    (store, p1)
}

/// A decision whose lease (A1-r5 Def. 5.4) ends at 1000.
fn decision(op: Op, obj: RevId, ppid: PolicyId, outcome: Outcome) -> Decision {
    Decision {
        op,
        ctx: CTX,
        obj,
        ppid,
        outcome,
        lease: Time(1000),
    }
}

#[test]
fn publication_is_recorded() {
    let dir = TempDir::new("audit-pub");
    let (store, p1) = published(&dir);
    let log = store.audit_records().unwrap();
    assert_eq!(log.len(), 1);
    assert_eq!(log[0].t, Time(100));
    assert_eq!(log[0].event, AuditEvent::PolicyPublished { ppid: pid(&p1) });
}

#[test]
fn decide_and_execute_in_one_transition() {
    let dir = TempDir::new("audit-exec");
    let (mut store, p1) = published(&dir);
    let d = decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow);
    let e;
    {
        let mut tr = store.begin(|| Time(150)).unwrap();
        let did = tr.decide(&d).unwrap();
        e = Execution {
            decision: did,
            ctx: CTX,
            op: Op::Offline,
            obj: rev(7),
            ppid: pid(&p1),
            shown: Shown::Range { off: 10, len: 5 },
        };
        tr.execute(&e).unwrap();
        tr.commit().unwrap();
    }
    let log: Vec<AuditRecord> = store.audit_records().unwrap();
    assert_eq!(log.len(), 3);
    assert_eq!(log[1].t, Time(150));
    assert_eq!(log[2].t, Time(150));
    assert!(matches!(&log[1].event, AuditEvent::Decide { decision, .. } if *decision == d));
    assert_eq!(log[2].event, AuditEvent::Exec(e));
}

#[test]
fn one_decision_covers_a_repeated_execution_under_the_same_cur() {
    let dir = TempDir::new("audit-repeat");
    let (mut store, p1) = published(&dir);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let did = tr
        .decide(&decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow))
        .unwrap();
    tr.commit().unwrap();
    let mut tr = store.begin(|| Time(160)).unwrap();
    tr.execute(&Execution {
        decision: did,
        ctx: CTX,
        op: Op::Offline,
        obj: rev(7),
        ppid: pid(&p1),
        shown: Shown::Unit(Digest([3; 32])),
    })
    .unwrap();
    tr.commit().unwrap();
    assert_eq!(store.audit_records().unwrap().len(), 3);
}

#[test]
fn decision_without_cur_is_refused() {
    let dir = TempDir::new("audit-no-cur");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(10)).unwrap();
    let stray = PolicyId(Digest([9; 32]));
    assert!(matches!(
        tr.decide(&decision(Op::Offline, rev(7), stray, Outcome::Allow)),
        Err(Error::PolicyMismatch)
    ));
}

#[test]
fn decision_must_be_made_under_cur() {
    let dir = TempDir::new("audit-ppid");
    let (mut store, _) = published(&dir);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let stray = PolicyId(Digest([9; 32]));
    assert!(matches!(
        tr.decide(&decision(Op::Offline, rev(7), stray, Outcome::Allow)),
        Err(Error::PolicyMismatch)
    ));
}

#[test]
fn execution_needs_an_allow_decision_of_the_same_operation_and_object() {
    let dir = TempDir::new("audit-allow");
    let (mut store, p1) = published(&dir);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let allow = tr
        .decide(&decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow))
        .unwrap();
    let deny = tr
        .decide(&decision(Op::Offline, rev(8), pid(&p1), Outcome::DenyRule))
        .unwrap();
    tr.commit().unwrap();
    let exec = |decision, op, obj| Execution {
        decision,
        ctx: CTX,
        op,
        obj,
        ppid: pid(&p1),
        shown: Shown::Object,
    };
    for e in [
        exec(deny, Op::Offline, rev(8)),
        exec(allow, Op::Export, rev(7)),
        exec(allow, Op::Offline, rev(8)),
    ] {
        let mut tr = store.begin(|| Time(160)).unwrap();
        assert!(
            matches!(tr.execute(&e), Err(Error::ExecWithoutAllow)),
            "{e:?}"
        );
    }
    assert_eq!(store.audit_records().unwrap().len(), 3);
}

#[test]
fn decision_under_an_older_cur_does_not_cover_an_execution() {
    let dir = TempDir::new("audit-old-cur");
    let (mut store, p1) = published(&dir);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let did = tr
        .decide(&decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow))
        .unwrap();
    tr.commit().unwrap();
    let p2 = policy(200, &[], &[]);
    let mut tr = store.begin(|| Time(200)).unwrap();
    tr.publish_policy(&p2, EPS).unwrap();
    tr.commit().unwrap();
    for (ppid, expected) in [(pid(&p1), "PolicyMismatch"), (pid(&p2), "ExecWithoutAllow")] {
        let mut tr = store.begin(|| Time(210)).unwrap();
        let r = tr.execute(&Execution {
            decision: did,
            ctx: CTX,
            op: Op::Offline,
            obj: rev(7),
            ppid,
            shown: Shown::Object,
        });
        assert_eq!(format!("{:?}", r.unwrap_err()), expected);
    }
}

#[test]
fn release_operations_are_not_pep_decisions() {
    let dir = TempDir::new("audit-relop");
    let (mut store, p1) = published(&dir);
    for op in [Op::Citation, Op::Translation, Op::DerivedDisplay] {
        let mut tr = store.begin(|| Time(150)).unwrap();
        assert!(
            tr.decide(&decision(op, rev(7), pid(&p1), Outcome::Allow))
                .is_err()
        );
    }
}

#[test]
fn execution_after_the_lease_of_its_decision_is_refused() {
    let dir = TempDir::new("audit-lease");
    let (mut store, p1) = published(&dir);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let did = tr
        .decide(&decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow))
        .unwrap();
    tr.commit().unwrap();
    let exec = Execution {
        decision: did,
        ctx: CTX,
        op: Op::Offline,
        obj: rev(7),
        ppid: pid(&p1),
        shown: Shown::Object,
    };
    let mut tr = store.begin(|| Time(1000)).unwrap();
    assert!(matches!(tr.execute(&exec), Err(Error::ExecWithoutAllow)));
    drop(tr);
    let mut tr = store.begin(|| Time(999)).unwrap();
    tr.execute(&exec).unwrap();
}

#[test]
fn execution_in_another_context_is_refused() {
    let dir = TempDir::new("audit-ctx");
    let (mut store, p1) = published(&dir);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let did = tr
        .decide(&decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow))
        .unwrap();
    tr.commit().unwrap();
    for ctx in [
        Context {
            subj: SubjId(2),
            ..CTX
        },
        Context {
            ter: TerrId(5),
            ..CTX
        },
        Context {
            pur: PurpId(0),
            ..CTX
        },
    ] {
        let mut tr = store.begin(|| Time(160)).unwrap();
        let r = tr.execute(&Execution {
            decision: did,
            ctx,
            op: Op::Offline,
            obj: rev(7),
            ppid: pid(&p1),
            shown: Shown::Object,
        });
        assert!(matches!(r, Err(Error::ExecWithoutAllow)), "{ctx:?}: {r:?}");
    }
}

#[test]
fn decision_lease_must_be_after_its_moment() {
    let dir = TempDir::new("audit-lease-shape");
    let (mut store, p1) = published(&dir);
    let mut tr = store.begin(|| Time(1000)).unwrap();
    assert!(
        tr.decide(&decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow))
            .is_err()
    );
}

#[test]
fn decision_outside_the_freshness_of_its_revision_is_refused() {
    // Π: iss 100, Δ 100 000, so Fresh is [100, 100 100) (A1-r5 Def. 5.1).
    let dir = TempDir::new("audit-fresh");
    let (mut store, p1) = published(&dir);
    let mut late = decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow);
    late.lease = Time(100_101);
    let mut tr = store.begin(|| Time(150)).unwrap();
    assert!(matches!(tr.decide(&late), Err(Error::NotFresh)));
    drop(tr);
    let mut tr = store.begin(|| Time(100_100)).unwrap();
    let mut after = decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow);
    after.lease = Time(100_200);
    assert!(matches!(tr.decide(&after), Err(Error::NotFresh)));
}

#[test]
fn decision_before_the_issue_of_its_revision_is_refused() {
    let dir = TempDir::new("audit-early");
    let mut store = Store::open(&dir.db()).unwrap();
    // Published at t = 100 with iss = 150 (within ε): decisions before 150
    // are not Fresh.
    let p1 = policy(150, &[], &[]);
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&p1, EPS).unwrap();
    assert!(matches!(
        tr.decide(&decision(Op::Offline, rev(7), pid(&p1), Outcome::Allow)),
        Err(Error::NotFresh)
    ));
}

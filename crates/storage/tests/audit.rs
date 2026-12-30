// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «AuditLog» and «Граница необратимого Exec»: the store decides by Cur and
//! records it; an execution needs an Allow decision of the same operation and object under
//! the same Cur.

mod common;

use common::{DELTA, EPS, TempDir, pid, policy, rev, rule, with_rules};
use idris_codec::{Object, write_policy};
use idris_core::{Context, Digest, Op, PurpId, RevId, SubjId, TerrId, Time};
use idris_evidence_core::{Effect, Policy, PolicyDecision};
use idris_storage::{
    AuditEvent, AuditRecord, Decision, DecisionId, Error, Execution, Shown, Store,
};

const CTX: Context = Context {
    subj: SubjId(0xfedc_ba98_7654_3210),
    ter: TerrId(0),
    pur: PurpId(1),
};

/// Fresh in [100, 100 100). Offline is allowed with the revision 7 and denied with 8, both
/// until 1000; the revision 9 is revoked from 120 on.
fn cur() -> Object {
    write_policy(&Policy {
        rvo: vec![(rev(9), Time(120))],
        ..with_rules(
            100,
            DELTA,
            vec![
                rule(1, Effect::Allow, Op::Offline, rev(7), 1000),
                rule(2, Effect::Deny, Op::Offline, rev(8), 1000),
            ],
        )
    })
}

fn published(dir: &TempDir) -> (Store, Object) {
    let mut store = Store::open(&dir.db()).unwrap();
    let p1 = cur();
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&p1, EPS).unwrap();
    tr.commit().unwrap();
    (store, p1)
}

/// The decision about offline with `obj` at `t`, committed.
fn decided(store: &mut Store, t: u64, obj: RevId) -> (DecisionId, Decision) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    let answer = tr.decide(Op::Offline, &CTX, obj).unwrap();
    tr.commit().unwrap();
    answer
}

fn execution((decision, d): (DecisionId, Decision), shown: Shown) -> Execution {
    Execution {
        decision,
        ctx: d.ctx,
        op: d.op,
        obj: d.obj,
        ppid: d.ppid,
        shown,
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
fn decision_is_the_answer_of_cur_and_is_recorded_with_every_outcome() {
    let dir = TempDir::new("audit-decide");
    let (mut store, p1) = published(&dir);
    let answers = [
        (rev(7), PolicyDecision::Allow, 1000),
        (rev(8), PolicyDecision::DenyRule, 1000),
        (rev(9), PolicyDecision::DenyRevoked, 100_100),
        (rev(10), PolicyDecision::Unknown, 100_100),
    ];
    for (seq, (obj, outcome, lease)) in (2..).zip(answers) {
        let (id, decision) = decided(&mut store, 150, obj);
        assert_eq!(id, DecisionId(seq));
        assert_eq!(
            decision,
            Decision {
                op: Op::Offline,
                ctx: CTX,
                obj,
                ppid: pid(&p1),
                outcome,
                lease: Time(lease),
            }
        );
        let log = store.audit_records().unwrap();
        assert_eq!(log.last().unwrap().t, Time(150));
        assert_eq!(
            log.last().unwrap().event,
            AuditEvent::Decide { id, decision }
        );
    }
}

/// Before the revocation of the revision 9 the answer has its moment as the lease.
#[test]
fn decision_is_made_at_the_moment_of_the_transition() {
    let dir = TempDir::new("audit-moment");
    let (mut store, _) = published(&dir);
    let (_, before) = decided(&mut store, 119, rev(9));
    assert_eq!(
        (before.outcome, before.lease),
        (PolicyDecision::Unknown, Time(120))
    );
    let (_, after) = decided(&mut store, 120, rev(9));
    assert_eq!(after.outcome, PolicyDecision::DenyRevoked);
}

#[test]
fn decide_and_execute_in_one_transition() {
    let dir = TempDir::new("audit-exec");
    let (mut store, _) = published(&dir);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let (id, decision) = tr.decide(Op::Offline, &CTX, rev(7)).unwrap();
    let e = execution((id, decision), Shown::Range { off: 10, len: 5 });
    tr.execute(&e).unwrap();
    tr.commit().unwrap();
    let log: Vec<AuditRecord> = store.audit_records().unwrap();
    assert_eq!(log.len(), 3);
    assert_eq!((log[1].t, log[2].t), (Time(150), Time(150)));
    assert_eq!(log[1].event, AuditEvent::Decide { id, decision });
    assert_eq!(log[2].event, AuditEvent::Exec(e));
}

#[test]
fn one_decision_covers_a_repeated_execution_under_the_same_cur() {
    let dir = TempDir::new("audit-repeat");
    let (mut store, _) = published(&dir);
    let answer = decided(&mut store, 150, rev(7));
    let mut tr = store.begin(|| Time(160)).unwrap();
    tr.execute(&execution(answer, Shown::Unit(Digest([3; 32]))))
        .unwrap();
    tr.commit().unwrap();
    assert_eq!(store.audit_records().unwrap().len(), 3);
}

#[test]
fn decision_without_cur_is_refused() {
    let dir = TempDir::new("audit-no-cur");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(10)).unwrap();
    assert!(matches!(
        tr.decide(Op::Offline, &CTX, rev(7)),
        Err(Error::NoPolicy)
    ));
}

#[test]
fn execution_needs_an_allow_decision_of_the_same_operation_and_object() {
    let dir = TempDir::new("audit-allow");
    let (mut store, _) = published(&dir);
    let allow = execution(decided(&mut store, 150, rev(7)), Shown::Object);
    let deny = execution(decided(&mut store, 150, rev(8)), Shown::Object);
    for e in [
        deny,
        Execution {
            op: Op::Export,
            ..allow
        },
        Execution {
            obj: rev(8),
            ..allow
        },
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
    let e = execution(decided(&mut store, 150, rev(7)), Shown::Object);
    let p2 = policy(200, &[], &[]);
    let mut tr = store.begin(|| Time(200)).unwrap();
    tr.publish_policy(&p2, EPS).unwrap();
    tr.commit().unwrap();
    for (ppid, expected) in [(pid(&p1), "PolicyMismatch"), (pid(&p2), "ExecWithoutAllow")] {
        let mut tr = store.begin(|| Time(210)).unwrap();
        let r = tr.execute(&Execution { ppid, ..e });
        assert_eq!(format!("{:?}", r.unwrap_err()), expected);
    }
}

#[test]
fn release_operations_are_not_pep_decisions() {
    let dir = TempDir::new("audit-relop");
    let (mut store, _) = published(&dir);
    for op in [Op::Citation, Op::Translation, Op::DerivedDisplay] {
        let mut tr = store.begin(|| Time(150)).unwrap();
        assert!(matches!(
            tr.decide(op, &CTX, rev(7)),
            Err(Error::Refused("audit record shape"))
        ));
    }
}

#[test]
fn execution_after_the_lease_of_its_decision_is_refused() {
    let dir = TempDir::new("audit-lease");
    let (mut store, _) = published(&dir);
    let e = execution(decided(&mut store, 150, rev(7)), Shown::Object);
    let mut tr = store.begin(|| Time(1000)).unwrap();
    assert!(matches!(tr.execute(&e), Err(Error::ExecWithoutAllow)));
    drop(tr);
    let mut tr = store.begin(|| Time(999)).unwrap();
    tr.execute(&e).unwrap();
}

#[test]
fn execution_in_another_context_is_refused() {
    let dir = TempDir::new("audit-ctx");
    let (mut store, _) = published(&dir);
    let e = execution(decided(&mut store, 150, rev(7)), Shown::Object);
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
        let r = tr.execute(&Execution { ctx, ..e });
        assert!(matches!(r, Err(Error::ExecWithoutAllow)), "{ctx:?}: {r:?}");
    }
}

#[test]
fn decision_needs_a_policy_that_has_begun_and_has_not_ended() {
    // Fresh is [iss, iss + Δ) (A1-r5 Def. 5.1), here [100, 100 100).
    let dir = TempDir::new("audit-fresh");
    let (mut store, _) = published(&dir);
    assert_eq!(decided(&mut store, 100_099, rev(10)).1.lease, Time(100_100));
    let mut tr = store.begin(|| Time(100_100)).unwrap();
    assert!(matches!(
        tr.decide(Op::Offline, &CTX, rev(10)),
        Err(Error::NotFresh)
    ));
    drop(tr);

    // Published at 100 with iss = 150 (within ε).
    let dir = TempDir::new("audit-early");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(100)).unwrap();
    tr.publish_policy(&policy(150, &[], &[]), EPS).unwrap();
    tr.commit().unwrap();
    let mut tr = store.begin(|| Time(149)).unwrap();
    assert!(matches!(
        tr.decide(Op::Offline, &CTX, rev(7)),
        Err(Error::NotFresh)
    ));
    drop(tr);
    decided(&mut store, 150, rev(7));
}

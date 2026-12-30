// SPDX-License-Identifier: MPL-2.0
//! pep_answer: eval and lease of A1-r5 Def. 5.3 and 5.4 for a request of the
//! PEP. Expected answers are written out from these definitions; those of
//! `answers_agree_with_the_model` were computed by the accepted Rocq model.
//! What eval and lease do with the rules and the revocations of Π is tested
//! through `admit_q`, in tests/admit_q/policy.rs and lease.rs.

use idris_core::*;
use idris_evidence_core::PolicyDecision::{Allow, DenyRevoked, DenyRule, Unknown};
use idris_evidence_core::*;

/// The context of every request below.
const C: Context = Context {
    subj: SubjId(4),
    ter: TerrId(5),
    pur: PurpId(6),
};

/// No byte is zero by default, so a part of the address that is lost shows.
fn rev(n: u64) -> RevId {
    let mut bytes = [7; 32];
    bytes[24..].copy_from_slice(&n.to_be_bytes());
    RevId(Digest(bytes))
}

/// A rule for every request of storage in [from, until).
fn rule(n: u64, eff: Effect, from: u64, until: u64) -> Rule {
    Rule {
        rid: RuleId(n),
        eff,
        subj: Pat::Any,
        obj: Pat::Any,
        ter: Pat::Any,
        pur: Pat::Any,
        op: Op::Storage,
        prv: Pat::Any,
        basis: BasisId(n),
        from: Time(from),
        until: Time(until),
    }
}

/// Fresh in [10, 110).
fn policy(rules: Vec<Rule>) -> Policy {
    Policy {
        pid: PolicyId(Digest([1; 32])),
        iss: Time(10),
        delta: 100,
        rules,
        rvb: vec![],
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        auth: vec![],
    }
}

/// The outcome and the lease for storage of revision 10 at t.
fn storage(pi: &Policy, t: u64) -> (PolicyDecision, u64) {
    let answer = pep_answer(pi, &C, rev(10), Op::Storage, Time(t));
    (answer.outcome, answer.lease.0)
}

/// The policy of tests/model/pep_answer_examples.v.
fn example() -> Policy {
    let of = |r: Rule, objects: &[u64]| Rule {
        obj: Pat::OneOf(objects.iter().map(|n| rev(*n)).collect()),
        ..r
    };
    let mut pi = policy(vec![
        of(rule(1, Effect::Allow, 0, 1000), &[10, 11, 12, 13]),
        Rule {
            basis: BasisId(1),
            ..of(rule(2, Effect::Deny, 0, 1000), &[11])
        },
        Rule {
            basis: BasisId(2),
            ..of(rule(3, Effect::Allow, 0, 1000), &[14])
        },
        Rule {
            basis: BasisId(1),
            op: Op::Index,
            ..of(rule(4, Effect::Allow, 60, 100), &[10])
        },
    ]);
    pi.rvb = vec![(BasisId(2), Time(40))];
    pi.rvo = vec![(rev(12), Time(45)), (rev(13), Time(130))];
    pi
}

/// The examples of docs/specs/evidence-core-examples.md: a line of the .txt
/// holds a request, its answer and whether the policy is fresh, which
/// `pep_answer` does not say.
#[test]
fn answers_agree_with_the_model() {
    let pi = example();
    let mut lines = include_str!("model/pep_answer_examples.txt").lines();
    assert_eq!(lines.next(), Some("WF accepts"));
    let mut cases = 0;
    for line in lines {
        let fields: Vec<&str> = line.split(' ').collect();
        let [t, op, obj, ":", outcome, lease, "fresh" | "not_fresh"] = fields[..] else {
            panic!("{line}");
        };
        let number = |field: &str, name: &str| -> u64 {
            let value = field.strip_prefix(name).expect(line);
            value.parse().expect(line)
        };
        let op = match op {
            "op=storage" => Op::Storage,
            "op=index" => Op::Index,
            _ => panic!("{line}"),
        };
        let expected = PepAnswer {
            outcome: match outcome {
                "allow" => Allow,
                "deny_rule" => DenyRule,
                "deny_revoked" => DenyRevoked,
                "unknown" => Unknown,
                _ => panic!("{line}"),
            },
            lease: Time(number(lease, "lease=")),
        };
        let (obj, t) = (rev(number(obj, "obj=")), Time(number(t, "t=")));
        assert_eq!(pep_answer(&pi, &C, obj, op, t), expected, "{line}");
        cases += 1;
    }
    assert_eq!(cases, 14);
}

type Miss = (&'static str, fn(&mut Rule));

/// Each field of a rule set to miss the request.
const MISSES: [Miss; 4] = [
    ("subj", |r| r.subj = Pat::OneOf(vec![SubjId(5), SubjId(6)])),
    ("obj", |r| r.obj = Pat::OneOf(vec![rev(11)])),
    ("ter", |r| r.ter = Pat::OneOf(vec![TerrId(4), TerrId(6)])),
    ("pur", |r| r.pur = Pat::OneOf(vec![PurpId(4), PurpId(5)])),
];

#[test]
fn the_request_has_the_context_and_the_object_it_was_given() {
    let exact = Rule {
        subj: Pat::OneOf(vec![C.subj]),
        obj: Pat::OneOf(vec![rev(10)]),
        ter: Pat::OneOf(vec![C.ter]),
        pur: Pat::OneOf(vec![C.pur]),
        ..rule(1, Effect::Allow, 0, 90)
    };
    assert_eq!(storage(&policy(vec![exact.clone()]), 50), (Allow, 90));

    for (field, miss) in MISSES {
        let mut r = exact.clone();
        miss(&mut r);
        assert_eq!(storage(&policy(vec![r]), 50), (Unknown, 110), "{field}");
    }
}

/// All 16 operations, although the product must not ask here about one that has
/// a provider.
#[test]
fn a_rule_answers_only_for_its_own_operation() {
    let all = || (0..16).map(|code| Op::from_code(code).expect("one of the 16"));
    for op in all() {
        let mut r = rule(1, Effect::Allow, 0, 90);
        r.op = op;
        let pi = policy(vec![r]);
        for asked in all() {
            let answer = pep_answer(&pi, &C, rev(10), asked, Time(50));
            let expected = if asked == op {
                (Allow, 90)
            } else {
                (Unknown, 110)
            };
            assert_eq!(
                (answer.outcome, answer.lease.0),
                expected,
                "{asked:?} by a rule for {op:?}"
            );
        }
    }
}

#[test]
fn a_rule_for_listed_providers_does_not_match() {
    let mut r = rule(1, Effect::Allow, 0, 90);
    r.prv = Pat::OneOf(vec![ProvId(0), ProvId(1)]);
    assert_eq!(storage(&policy(vec![r]), 50), (Unknown, 110));
}

/// Each outcome with a change ahead, at 70, and without one.
#[test]
fn the_lease_is_computed_with_every_outcome() {
    let allow = |from, until| rule(1, Effect::Allow, from, until);
    let deny = |until| rule(2, Effect::Deny, 0, until);

    assert_eq!(storage(&policy(vec![allow(0, 70)]), 50), (Allow, 70));
    assert_eq!(storage(&policy(vec![allow(0, 200)]), 50), (Allow, 110));

    let denied = |until| policy(vec![allow(0, 200), deny(until)]);
    assert_eq!(storage(&denied(70), 50), (DenyRule, 70));
    assert_eq!(storage(&denied(200), 50), (DenyRule, 110));

    // A second revocation of the same object, then of the same basis: a
    // moment of Chg, although nothing changes at it.
    let mut pi = policy(vec![allow(0, 200)]);
    pi.rvo = vec![(rev(10), Time(40))];
    assert_eq!(storage(&pi, 50), (DenyRevoked, 110));
    pi.rvo.push((rev(10), Time(70)));
    assert_eq!(storage(&pi, 50), (DenyRevoked, 70));
    let mut pi = policy(vec![allow(0, 200)]);
    pi.rvb = vec![(BasisId(1), Time(40))];
    assert_eq!(storage(&pi, 50), (DenyRevoked, 110));
    pi.rvb.push((BasisId(1), Time(70)));
    assert_eq!(storage(&pi, 50), (DenyRevoked, 70));

    assert_eq!(storage(&policy(vec![allow(70, 200)]), 50), (Unknown, 70));
    assert_eq!(storage(&policy(vec![]), 50), (Unknown, 110));
}

/// Fresh in [10, 110): the rule ends before that, then after it.
#[test]
fn a_policy_that_is_not_fresh_answers_for_the_moment_asked() {
    let until = |x| policy(vec![rule(1, Effect::Allow, 0, x)]);
    assert_eq!(storage(&until(7), 5), (Allow, 7));
    assert_eq!(storage(&until(7), 7), (Unknown, 110));
    assert_eq!(storage(&until(130), 129), (Allow, 110));
    assert_eq!(storage(&until(130), 130), (Unknown, 110));
}

/// Lemma L5.2 of A1-r5, on the examples; here also for the moments before the
/// policy begins. After its end the lease is past, and there is nothing to check.
#[test]
fn the_outcome_stays_the_same_until_the_lease() {
    let pi = example();
    let mut changes = 0;
    for op in [Op::Storage, Op::Index] {
        for obj in 10..=15 {
            let at = |t| pep_answer(&pi, &C, rev(obj), op, Time(t));
            for t in 0..150 {
                let now = at(t);
                for later in t..now.lease.0 {
                    assert_eq!(at(later), now, "{op:?} of {obj} at {t} and {later}");
                }
                changes += usize::from(at(t + 1).outcome != now.outcome);
            }
        }
    }
    // Revisions 12 and 13 are revoked for both operations, the basis of storage
    // of 14 too; index of 10 begins and ends.
    assert_eq!(changes, 7);
}

#[test]
fn a_policy_whose_end_exceeds_u64_has_the_exact_outcome_and_a_lease_within_u64() {
    const MAX: u64 = u64::MAX;
    for (delta, end) in [(9, MAX - 1), (10, MAX), (11, MAX), (MAX, MAX)] {
        let with = |rules| Policy {
            iss: Time(MAX - 10),
            delta,
            ..policy(rules)
        };
        let t = MAX - 5;
        // No change is ahead: the end of the policy, in the model
        // iss + Δ even beyond u64.
        assert_eq!(storage(&with(vec![]), t), (Unknown, end), "{delta}");
        // A change is ahead: exact.
        let until = |x| with(vec![rule(1, Effect::Allow, 0, x)]);
        assert_eq!(storage(&until(MAX - 2), t), (Allow, MAX - 2), "{delta}");
        assert_eq!(storage(&until(MAX), t), (Allow, end), "{delta}");
    }
}

// SPDX-License-Identifier: MPL-2.0
//! The display of a source (docs/specs/quote-path.md «Показ»): what is decided and recorded
//! before anything is sent, and when nothing is.

use std::sync::{Mutex, mpsc};
use std::time::Duration;

use idris_core::{Digest, Op, Time};
use idris_evidence_core::{Effect, Policy, PolicyDecision};
use idris_package::Package;

use super::common::{CTX, DELTA, EPS, FOREVER, TempDir, rule, with_rules};
use super::content::{damage, publish};
use super::request::{acquired, place, rqid, store_with, text};
use super::unit::{save, signed, unit_of};
use crate::*;

const ALLOW: Option<(Effect, u64)> = Some((Effect::Allow, FOREVER));

/// Π from `iss` on with a rule for each operation with `book` that `rule_of` gives an effect
/// and an end.
fn policy(iss: u64, book: &Package, rule_of: impl Fn(Op) -> Option<(Effect, u64)>) -> Policy {
    let ops = [Op::Offline, Op::Storage, Op::Index, Op::Cache];
    let rules = (1..).zip(ops).filter_map(|(rid, op)| {
        let (eff, until) = rule_of(op)?;
        Some(rule(rid, eff, op, book.rev(), until))
    });
    with_rules(iss, DELTA, rules.collect())
}

/// A database with `book` under a Π from 101 on that allows everything, the requests 1 and 2,
/// and the unit "one" of the request 1.
fn store_with_a_unit(dir: &TempDir, book: &Package) -> Store {
    let mut store = store_with(dir, book);
    acquired(&mut store, place(book, 0, 3), 1);
    acquired(&mut store, place(book, 4, 3), 2);
    publish(&mut store, 101, &policy(101, book, |_| ALLOW));
    save(&mut store, 101, rqid(1), &signed("one")).unwrap();
    store
}

fn address(name: &str) -> Digest {
    unit_of(&signed(name)).address
}

/// The operations of a display in the order that [`Store::show`] names, and what is executed
/// of each.
type Operations = Vec<(Op, Vec<Shown>)>;

/// Every kind of a display in [`store_with_a_unit`].
fn channels() -> Vec<(Part, Operations)> {
    let stretches = vec![Stretch { aoff: 0, len: 3 }, Stretch { aoff: 4, len: 2 }];
    let ranges = vec![
        Shown::Range { off: 0, len: 3 },
        Shown::Range { off: 4, len: 2 },
    ];
    let quote = |n, name| Part::Quote {
        rqid: rqid(n),
        unit: address(name),
    };
    let unit = |name| vec![Shown::Unit(address(name))];
    let object = || vec![Shown::Object];
    vec![
        (
            Part::Fragments(stretches),
            vec![
                (Op::Offline, ranges),
                (Op::Storage, object()),
                (Op::Index, object()),
            ],
        ),
        (
            Part::Fragments(vec![]),
            vec![
                (Op::Offline, vec![]),
                (Op::Storage, object()),
                (Op::Index, object()),
            ],
        ),
        (
            quote(1, "one"),
            vec![
                (Op::Offline, unit("one")),
                (Op::Storage, object()),
                (Op::Cache, unit("one")),
            ],
        ),
        // Another unit than the saved one, and a request without a unit.
        (
            quote(1, "two"),
            vec![(Op::Offline, unit("two")), (Op::Storage, object())],
        ),
        (
            quote(2, "one"),
            vec![(Op::Offline, unit("one")), (Op::Storage, object())],
        ),
        (
            Part::Page(3),
            vec![(Op::Offline, vec![Shown::Page(3)]), (Op::Storage, object())],
        ),
    ]
}

fn source(book: &Package, part: Part, limit: Option<u64>) -> Display<&'static str> {
    Display::Source {
        content: "content",
        rev: book.rev(),
        part,
        limit: limit.map(Time),
    }
}

fn refusal(whole: bool) -> Display<&'static str> {
    let content = "refusal";
    Display::Refusal { content, whole }
}

type Sent = Option<(&'static str, Option<Time>)>;

/// The answer to a display at `t`, and what was sent.
fn show(
    store: &mut Store,
    t: u64,
    display: Display<&'static str>,
) -> (Result<Displayed, Error>, Sent) {
    let mut sent = None;
    let answer = store.show(
        || Time(t),
        |_| Ok(display),
        |content, until| sent = Some((content, until)),
    );
    (answer, sent)
}

/// The operations and the outcomes of the decisions in `log`, which has nothing else.
fn decided(log: &[AuditRecord]) -> Vec<(Op, PolicyDecision)> {
    let decided = log.iter().map(|record| match record.event {
        AuditEvent::Decide { decision, .. } => (decision.op, decision.outcome),
        _ => panic!("{record:?}"),
    });
    decided.collect()
}

#[test]
fn display_records_all_its_decisions_and_then_its_executions() {
    let dir = TempDir::new("show-records");
    let book = text("one two");
    let mut store = store_with_a_unit(&dir, &book);
    let subj = store.current_release_key().unwrap().unwrap().subject();
    let ppid = store.current_policy().unwrap().unwrap().pid;
    for (t, (part, operations)) in (102..).zip(channels()) {
        let before = store.audit_records().unwrap().len();
        let (answer, sent) = show(&mut store, t, source(&book, part.clone(), None));
        assert_eq!(answer.unwrap(), Displayed::Sent);
        assert_eq!(sent, Some(("content", Some(Time(101 + DELTA)))));

        let log = store.audit_records().unwrap();
        let (decisions, executions) = log[before..].split_at(operations.len());
        let mut expected = vec![];
        for (record, (op, shown)) in decisions.iter().zip(operations) {
            let AuditEvent::Decide { id, decision } = record.event else {
                panic!("{record:?}");
            };
            assert_eq!(
                (decision.op, decision.obj, decision.ppid, decision.outcome),
                (op, book.rev(), ppid, PolicyDecision::Allow),
                "{part:?}"
            );
            let ctx = decision.ctx;
            assert_eq!((ctx.subj, ctx.ter.0, ctx.pur.0), (subj, 0, 0));
            expected.extend(shown.into_iter().map(|shown| {
                AuditEvent::Exec(Execution {
                    decision: id,
                    ctx,
                    op,
                    obj: book.rev(),
                    ppid,
                    shown,
                })
            }));
        }
        let executed: Vec<_> = executions.iter().map(|record| record.event).collect();
        assert_eq!(executed, expected, "{part:?}");
        assert!(log[before..].iter().all(|record| record.t == Time(t)));
    }
}

#[test]
fn nothing_is_sent_or_executed_unless_every_operation_is_allowed() {
    let dir = TempDir::new("show-refused");
    let book = text("one two");
    let mut store = store_with_a_unit(&dir, &book);
    let mut t = 101;
    for (part, operations) in channels() {
        for (refused, _) in &operations {
            for (rule, outcome) in [
                (Some((Effect::Deny, FOREVER)), PolicyDecision::DenyRule),
                (None, PolicyDecision::Unknown),
            ] {
                t += 1;
                let rule_of = |op| if op == *refused { rule } else { ALLOW };
                publish(&mut store, t, &policy(t, &book, rule_of));
                let before = store.audit_records().unwrap().len();
                t += 1;
                let (answer, sent) = show(&mut store, t, source(&book, part.clone(), None));
                assert_eq!(answer.unwrap(), Displayed::Refused(outcome), "{part:?}");
                assert_eq!(sent, None);
                let expected = operations.iter().map(|&(op, _)| {
                    let allowed = PolicyDecision::Allow;
                    (op, if op == *refused { outcome } else { allowed })
                });
                let log = store.audit_records().unwrap();
                assert_eq!(decided(&log[before..]), expected.collect::<Vec<_>>());
                assert_eq!(store.watermark().unwrap(), Some(Time(t)));
            }
        }
    }
}

#[test]
fn reason_is_that_of_the_first_refused_operation() {
    let dir = TempDir::new("show-reason");
    let book = text("one two");
    let mut store = store_with_a_unit(&dir, &book);
    let (deny, unknown) = (Some((Effect::Deny, FOREVER)), None);
    for (t, offline, storage, index, outcome) in [
        (110, deny, unknown, unknown, PolicyDecision::DenyRule),
        (120, unknown, deny, deny, PolicyDecision::Unknown),
        (130, ALLOW, deny, unknown, PolicyDecision::DenyRule),
        (140, ALLOW, unknown, deny, PolicyDecision::Unknown),
    ] {
        let rule_of = |op| match op {
            Op::Offline => offline,
            Op::Storage => storage,
            _ => index,
        };
        publish(&mut store, t, &policy(t, &book, rule_of));
        let nothing = source(&book, Part::Fragments(vec![]), None);
        let (answer, sent) = show(&mut store, t, nothing);
        assert_eq!(answer.unwrap(), Displayed::Refused(outcome), "{t}");
        assert_eq!(sent, None);
    }
    let mut revoked = policy(150, &book, |_| ALLOW);
    revoked.rvo = vec![(book.rev(), Time(150))];
    publish(&mut store, 150, &revoked);
    let (answer, _) = show(&mut store, 150, source(&book, Part::Page(1), None));
    assert_eq!(
        answer.unwrap(),
        Displayed::Refused(PolicyDecision::DenyRevoked)
    );
}

#[test]
fn content_is_sent_until_the_first_end_of_a_right_or_the_limit_of_the_reader() {
    let dir = TempDir::new("show-until");
    let book = text("one two");
    let mut store = store_with_a_unit(&dir, &book);
    let mut t = 101;
    for (part, operations) in channels() {
        for ending in [Op::Offline, Op::Storage, Op::Index, Op::Cache] {
            t += 1;
            let rule_of = |op| Some((Effect::Allow, if op == ending { 500 } else { FOREVER }));
            publish(&mut store, t, &policy(t, &book, rule_of));
            // The end of a right that the display does not need does not count.
            let needed = operations.iter().any(|(op, _)| *op == ending);
            let end = if needed { 500 } else { t + DELTA };
            for (limit, until) in [(None, end), (Some(400), 400), (Some(FOREVER), end)] {
                let (answer, sent) = show(&mut store, t, source(&book, part.clone(), limit));
                assert_eq!(answer.unwrap(), Displayed::Sent);
                assert_eq!(sent, Some(("content", Some(Time(until)))), "{part:?}");
            }
        }
    }
}

#[test]
fn refusal_of_the_gate_is_sent_without_a_record_and_without_an_end() {
    let dir = TempDir::new("show-gate");
    let mut store = store_with_a_unit(&dir, &text("one two"));
    let log = store.audit_records().unwrap();
    for (t, whole) in [(102, false), (103, true)] {
        let (answer, sent) = show(&mut store, t, refusal(whole));
        assert_eq!(answer.unwrap(), Displayed::Sent);
        assert_eq!(sent, Some(("refusal", None)));
        assert_eq!(store.watermark().unwrap(), Some(Time(t)));
    }
    assert_eq!(store.audit_records().unwrap(), log);
}

#[test]
fn only_the_refusal_of_a_whole_unit_is_sent_without_a_policy_in_force() {
    let dir = TempDir::new("show-fresh");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    let mut tr = store.begin(|| Time(150)).unwrap();
    let next = idris_codec::write_policy(&policy(200, &book, |_| ALLOW));
    tr.publish_policy(&next, EPS).unwrap();
    tr.commit().unwrap();
    let log = store.audit_records().unwrap();
    let page = || source(&book, Part::Page(1), None);
    for (t, w) in [(199, 150), (200 + DELTA, 199 + DELTA)] {
        for display in [refusal(false), page()] {
            let (answer, sent) = show(&mut store, t, display);
            assert!(matches!(answer, Err(Error::NotFresh)), "{answer:?}");
            assert_eq!(sent, None);
            assert_eq!(store.watermark().unwrap(), Some(Time(w)));
        }
        let (answer, sent) = show(&mut store, t, refusal(true));
        assert_eq!(answer.unwrap(), Displayed::Sent);
        assert_eq!(sent, Some(("refusal", None)));
        if t == 199 {
            for t in [200, 199 + DELTA] {
                let (answer, _) = show(&mut store, t, refusal(false));
                assert_eq!(answer.unwrap(), Displayed::Sent, "{t}");
            }
        }
    }
    assert_eq!(store.audit_records().unwrap(), log);

    let empty = TempDir::new("show-no-policy");
    let mut store = Store::open(&empty.db()).unwrap();
    for display in [refusal(false), page()] {
        let (answer, sent) = show(&mut store, 100, display);
        assert!(matches!(answer, Err(Error::NoPolicy)), "{answer:?}");
        assert_eq!(sent, None);
    }
    let (answer, _) = show(&mut store, 100, refusal(true));
    assert_eq!(answer.unwrap(), Displayed::Sent);
}

/// The error of a reader that finds its display closed.
#[derive(Debug)]
enum Failed {
    Closed,
    Store(Error),
}

impl From<Error> for Failed {
    fn from(e: Error) -> Failed {
        Failed::Store(e)
    }
}

#[test]
fn display_that_the_reader_refuses_leaves_nothing() {
    let dir = TempDir::new("show-closed");
    let mut store = store_with_a_unit(&dir, &text("one two"));
    let log = store.audit_records().unwrap();
    let answer = store.show(
        || Time(102),
        |tr| {
            // The reader sees the moment and the database of the transition.
            assert_eq!(tr.time(), Time(102));
            assert_eq!(tr.stored_unit(rqid(1))?, Some(unit_of(&signed("one"))));
            Err::<Display<()>, _>(Failed::Closed)
        },
        |(), _| panic!("nothing to send"),
    );
    assert!(matches!(answer, Err(Failed::Closed)), "{answer:?}");
    let answer = store.show(
        || Time(100),
        |_| -> Result<Display<()>, Failed> { panic!("nothing to read") },
        |(), _| panic!("nothing to send"),
    );
    assert!(
        matches!(answer, Err(Failed::Store(Error::ClockBehindWatermark))),
        "{answer:?}"
    );
    assert_eq!(store.watermark().unwrap(), Some(Time(101)));
    assert_eq!(store.audit_records().unwrap(), log);
}

#[test]
fn nothing_is_sent_if_the_commit_fails() {
    let dir = TempDir::new("show-commit");
    let book = text("one two");
    let mut store = store_with_a_unit(&dir, &book);
    let log = store.audit_records().unwrap();
    for display in [source(&book, Part::Page(1), None), refusal(true)] {
        let answer = store.show(
            || Time(102),
            |tr| {
                // A request without its Entry, which only COMMIT refuses.
                let broken = "PRAGMA defer_foreign_keys = ON; \
                     INSERT INTO quote_request (rqid, rev, aoff, len, fb, loc) \
                     VALUES (zeroblob(32), zeroblob(32), 0, 1, 0, zeroblob(8))";
                tr.tx.execute_batch(broken).map_err(Error::from)?;
                Ok::<_, Error>(display)
            },
            |_, _| panic!("sent without a record"),
        );
        let e = answer.unwrap_err().to_string();
        assert!(e.contains("FOREIGN KEY constraint failed"), "{e}");
        assert_eq!(store.watermark().unwrap(), Some(Time(101)));
        assert_eq!(store.audit_records().unwrap(), log);
    }
    let (answer, _) = show(&mut store, 102, source(&book, Part::Page(1), None));
    assert_eq!(answer.unwrap(), Displayed::Sent);
}

/// Without the unit the display would do without the decision about cache.
#[test]
fn quote_is_not_displayed_while_the_saved_unit_of_its_request_is_damaged() {
    let dir = TempDir::new("show-damaged");
    let book = text("one two");
    let mut store = store_with_a_unit(&dir, &book);
    damage(&store, "release_unit", "su = x'00'");
    let log = store.audit_records().unwrap();
    let quote = Part::Quote {
        rqid: rqid(1),
        unit: address("one"),
    };
    let (answer, sent) = show(&mut store, 102, source(&book, quote, None));
    assert!(matches!(answer, Err(Error::Corrupt("unit"))), "{answer:?}");
    assert_eq!(sent, None);
    assert_eq!(store.watermark().unwrap(), Some(Time(101)));
    assert_eq!(store.audit_records().unwrap(), log);
}

#[test]
fn display_before_the_first_key_is_decided_for_the_subject_0() {
    let dir = TempDir::new("show-no-key");
    let book = text("one two");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(100, &book, |_| ALLOW));
    assert_eq!(store.current_release_key().unwrap(), None);
    let (answer, _) = show(&mut store, 100, source(&book, Part::Page(1), None));
    assert_eq!(answer.unwrap(), Displayed::Sent);
    let log = store.audit_records().unwrap();
    let asked = log.iter().filter_map(|record| match record.event {
        AuditEvent::Decide { decision, .. } => Some(decision.ctx),
        _ => None,
    });
    assert_eq!(asked.collect::<Vec<_>>(), [CTX, CTX]);
}

/// Д5: whoever publishes Π waits until the content is handed over.
#[test]
fn policy_is_published_before_a_display_or_after_it() {
    let dir = TempDir::new("show-publication");
    let book = text("one two");
    let store = Mutex::new(store_with_a_unit(&dir, &book));
    let before = store.lock().unwrap().audit_records().unwrap().len();
    let page = || source(&book, Part::Page(1), None);
    let (ask, asked) = mpsc::channel();
    let (tell, published) = mpsc::channel();
    let nothing = policy(102, &book, |_| None);
    let shared = &store;
    std::thread::scope(|s| {
        s.spawn(move || {
            asked.recv().unwrap();
            publish(&mut shared.lock().unwrap(), 102, &nothing);
            tell.send(()).unwrap();
        });
        let answer = store.lock().unwrap().show(
            || Time(102),
            // With `ask`, so that the thread does not wait for ever if nothing is read.
            move |_| {
                ask.send(()).unwrap();
                Ok::<_, Error>(page())
            },
            |_, _| {
                let waited = published.recv_timeout(Duration::from_millis(100));
                assert_eq!(waited, Err(mpsc::RecvTimeoutError::Timeout));
            },
        );
        assert_eq!(answer.unwrap(), Displayed::Sent);
        published.recv().unwrap();
    });
    let mut store = store.into_inner().unwrap();
    let log = store.audit_records().unwrap();
    assert_eq!(log.len(), before + 5);
    let last = log[before + 4].event;
    assert!(
        matches!(last, AuditEvent::PolicyPublished { .. }),
        "{last:?}"
    );
    let (answer, sent) = show(&mut store, 102, page());
    assert_eq!(answer.unwrap(), Displayed::Refused(PolicyDecision::Unknown));
    assert_eq!(sent, None);
}

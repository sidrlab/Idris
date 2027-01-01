// SPDX-License-Identifier: MPL-2.0
//! Random sequences of commands and of what happens between and within them: a new policy, a
//! revocation, an import, a cleanup, another key, another time. After each step nothing of a
//! source has been shown without the Allow that this display has recorded
//! (docs/specs/quote-path.md «Показ»), and a policy that the test reads by itself allows it too,
//! until the moment that the answer names.

use std::collections::BTreeMap;
use std::sync::Arc;

use idris_codec::write_policy;
use idris_core::{AnchorId, BasisId, EvId, Op, PolicyId, RevId, RuleId, Time};
use idris_evidence_core::{Effect, Pat, Policy, PolicyDecision, Rule};
use idris_package::Package;
use idris_storage::{AuditEvent, AuditRecord, Error, Passage, Shown};

use super::common::{FOREVER, package_with_pages, rule};
use super::desk::{CITE, DAY, Desk, Hook, T, close, desk, picture, policy};
use crate::quote::{Citing, Step};
use crate::{Answer, Closed, Next, Page, Quote, Unavailable};

/// A policy, a right or a revocation that changes soon does it within so many ticks.
const SOON: usize = 1000;

/// Nothing here damages the database, so this is the answer only to a command for a quote that has
/// used up its second try, and one event within a command is too few for that.
const FAILED: Answer = Answer::Unavailable(Unavailable::Failed);

/// The places that are asked for: a book, `aoff` and `len`. The second has one of the two Anchors
/// of its page, the fourth a gap between two pages, the last no page.
const PLACES: [(usize, u64, u64); 6] = [
    (0, 0, 6),
    (0, 7, 6),
    (0, 7, 13),
    (0, 0, 13),
    (1, 0, 6),
    (1, 7, 3),
];

fn books() -> [Package; 2] {
    let first = [(1, 0, 6, "i"), (2, 7, 14, "ii"), (2, 14, 20, "iii")];
    [
        package_with_pages("a", b"pdf a", "ab cd. ab ef, gh ab.", &first),
        package_with_pages("b", b"pdf b", "ab gh. cd.", &[(1, 0, 6, "1")]),
    ]
}

/// SplitMix64.
struct Random(u64);

impl Random {
    /// A number below `n`.
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        usize::try_from((z ^ (z >> 31)) % n as u64).unwrap()
    }

    fn one<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())]
    }
}

/// Something that happens besides the commands.
#[derive(Debug)]
enum Event {
    Clock(u64),
    /// Cur is this policy from its iss on.
    Publish(Policy),
    /// A pass of the schedule: it cleans up, imports the first book and opens the display.
    Pass,
    /// An import of the second book.
    Import,
    LoseSeeds,
    CloseKeyStore(bool),
    ReplaceKey,
    CloseDisplay,
}

struct Stage {
    desk: Desk,
    books: [Package; 2],
}

impl Stage {
    fn happen(&self, event: Event) {
        let desk = &self.desk;
        match event {
            Event::Clock(t) => desk.hand.set(t),
            Event::Publish(policy) => {
                desk.hand.set(policy.iss.0);
                desk.publish(&policy);
            }
            Event::Pass => {
                desk.store(|store| desk.core.pass(store));
                let clock = Err(Unavailable::Closed(Closed::Clock));
                let opened = desk.core.opened();
                assert!(opened.is_ok() || opened == clock, "{opened:?}");
            }
            Event::Import => {
                let imported = desk.store(|store| {
                    let ctx = store.context().unwrap();
                    store.import_package(|| desk.hand.now(), &ctx, &self.books[1])
                });
                let refused =
                    matches!(imported, Err(Error::ClockBehindWatermark | Error::NotFresh));
                assert!(imported.is_ok() || refused, "{imported:?}");
            }
            Event::LoseSeeds => desk.vault.lose(),
            Event::CloseKeyStore(closed) => desk.vault.set_closed(closed),
            Event::ReplaceKey => assert_ne!(desk.replace_key(), FAILED),
            Event::CloseDisplay => desk.close(Closed::Unchecked),
        }
    }
}

struct World {
    stage: Arc<Stage>,
    random: Random,
    /// The latest moment that the clock has shown.
    latest: u64,
    /// Every policy that there was or is about to be.
    policies: Vec<(PolicyId, Policy)>,
    /// The Entries that the commands have named, for their revocations.
    entries: Vec<EvId>,
    /// The place that was asked for last, and whether its quote may come without its page.
    last: Option<(Passage, bool)>,
    /// The commands for a quote that have begun and not ended.
    begun: Vec<Begun>,
    /// How often there was an answer of each kind.
    told: BTreeMap<String, usize>,
    /// The steps so far, for a failure.
    story: Vec<String>,
}

impl Drop for World {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("{}", self.story.join("\n"));
        }
    }
}

impl World {
    fn new(seed: u64) -> World {
        let books = books();
        let first = policy(T, &[&books[0], &books[1]], &CITE);
        let desk = desk(&first, &[&books[0], &books[1]]);
        World {
            stage: Arc::new(Stage { desk, books }),
            random: Random(seed),
            latest: T,
            policies: vec![addressed(first)],
            entries: vec![],
            last: None,
            begun: vec![],
            told: BTreeMap::new(),
            story: vec![format!("seed {seed}")],
        }
    }

    fn step(&mut self) {
        if self.random.below(5) < 2 {
            let event = self.event();
            self.stage.happen(event);
        } else {
            self.command();
        }
    }

    fn event(&mut self) -> Event {
        let event = match self.random.below(20) {
            0..=3 => {
                // To the next change, or to any moment.
                let soon = self.latest + 1..=self.latest + SOON as u64;
                let changes = changes(&self.policies.last().unwrap().1).into_iter();
                let next = changes.filter(|moment| soon.contains(moment)).min();
                let next = next.filter(|_| self.random.below(2) == 0);
                let any = 1 + self.random.below(SOON) as u64;
                self.latest = next.unwrap_or(self.latest + any);
                Event::Clock(self.latest)
            }
            4 if self.random.below(2) == 0 => {
                Event::Clock(self.latest - 1 - self.random.below(SOON) as u64)
            }
            5..=8 => Event::Publish(self.policy()),
            9 | 10 => Event::Import,
            11 if self.random.below(2) == 0 => Event::LoseSeeds,
            12 => Event::CloseKeyStore(self.random.below(6) == 0),
            13 | 14 => Event::ReplaceKey,
            15 if self.random.below(3) == 0 => Event::CloseDisplay,
            _ => Event::Pass,
        };
        self.story.push(format!("{event:?}"));
        event
    }

    /// A newer policy. It allows most operations for good, some until or from a moment soon, and
    /// some not at all. What was revoked stays so (S9), except that the bases are new ones.
    fn policy(&mut self) -> Policy {
        let random = &mut self.random;
        let iss = self.latest + 1 + random.below(SOON) as u64;
        self.latest = iss;
        let last = &self.policies.last().unwrap().1;
        let mut new = Policy {
            iss: Time(iss),
            delta: random.one(&[SOON as u64, 30 * DAY, 30 * DAY, 30 * DAY]),
            rules: vec![],
            ..last.clone()
        };
        // At once in a third of the cases.
        let soon = |random: &mut Random| match random.below(3) {
            0 => Time(iss),
            _ => Time(iss + random.below(SOON) as u64),
        };
        let first = 100 * self.policies.len() as u64;
        for (book, op) in (0..2).flat_map(|book| CITE.map(|op| (book, op))) {
            let rev = self.stage.books[book].rev();
            let number = first + new.rules.len() as u64;
            let allow = Rule {
                basis: BasisId(number),
                ..rule(number, Effect::Allow, op, rev, FOREVER)
            };
            let spoiled = random.below(40);
            let moment = soon(random);
            new.rules.push(match spoiled {
                0 => continue,
                1 => Rule {
                    until: Time(moment.0 + 1),
                    ..allow
                },
                2 => Rule {
                    from: moment,
                    ..allow
                },
                _ => allow,
            });
            if spoiled == 3 {
                new.rvb.push((BasisId(number), moment));
            }
            if spoiled == 4 {
                new.rules.push(Rule {
                    rid: RuleId(number + 1),
                    from: moment,
                    ..rule(0, Effect::Deny, op, rev, FOREVER)
                });
            }
        }
        // Nothing twice: then the earlier moment would count.
        if random.below(16) == 0 {
            let rev = self.stage.books[random.below(2)].rev();
            if new.rvo.iter().all(|(revoked, _)| *revoked != rev) {
                new.rvo.push((rev, soon(random)));
            }
        }
        if random.below(3) == 0 {
            let anchors = self.stage.books.iter().flat_map(|book| book.anchors());
            let anchors: Vec<AnchorId> = anchors.map(|anchor| anchor.aid).collect();
            let aid = random.one(&anchors);
            if new.rva.iter().all(|(revoked, _)| *revoked != aid) {
                new.rva.push((aid, soon(random)));
            }
        }
        if random.below(6) == 0 && !self.entries.is_empty() {
            let ev = random.one(&self.entries);
            if new.rve.iter().all(|(revoked, _)| *revoked != ev) {
                new.rve.push((ev, soon(random)));
            }
        }
        self.policies.push(addressed(new.clone()));
        new
    }

    /// Have something happen within the next command, in some of the cases: when it draws a page or
    /// looks for a seed, and the database is free, or when its display has begun.
    fn meanwhile(&mut self) {
        let desk = &self.stage.clone().desk;
        match self.random.below(80) {
            0 => {
                self.story
                    .push("as the clock is read: CloseDisplay".to_owned());
                desk.at_the_next_reading(|core| close(core, Closed::Unchecked));
            }
            1..=40 => {
                self.story.push("meanwhile:".to_owned());
                let (stage, event) = (self.stage.clone(), self.event());
                let hook = Hook::default();
                hook.set(move || stage.happen(event));
                let same = hook.clone();
                desk.while_drawing(move |_| hook.fire());
                desk.vault.at_the_next_look(move || same.fire());
            }
            _ => {}
        }
    }

    fn command(&mut self) {
        self.meanwhile();
        let stage = self.stage.clone();
        let desk = &stage.desk;
        let before = desk.log().len();
        let (answers, asked, again) = match self.random.below(12) {
            0 | 1 => (self.search(), None, false),
            2 | 3 => {
                let (book, page) = self.random.one(&[(0, 0), (0, 1), (1, 0), (1, 1)]);
                self.story.push(format!("page {page} of the book {book}"));
                (
                    vec![desk.page(stage.books[book].rev(), page, 9)],
                    None,
                    false,
                )
            }
            number => {
                let (book, aoff, len) = self.random.one(&PLACES);
                let rev = stage.books[book].rev();
                let other = (Passage { rev, aoff, len }, self.random.below(2) == 0);
                // Every second time the same as before.
                let last = self.last.filter(|_| self.random.below(2) == 0);
                let (place, fb) = last.unwrap_or(other);
                self.last = Some((place, fb));
                let asked = self.last;
                if number < 6 {
                    self.story.push(format!("quote {asked:?}"));
                    (vec![desk.quote(&place, fb)], asked, false)
                } else if number < 8 {
                    self.story.push(format!("share {asked:?}"));
                    (vec![desk.share(&place, fb)], asked, false)
                } else {
                    if self.begun.len() < 3 {
                        self.begun.push(Begun {
                            place,
                            fb,
                            citing: Citing::new(place, fb),
                            asks: 0,
                            releases: 0,
                        });
                    }
                    self.go_on()
                }
            }
        };
        assert!(again || !answers.contains(&FAILED), "failed at once");
        self.check(before, &answers, asked);
        for answer in &answers {
            self.story.push(format!("-> {answer:?}"));
            *self.told.entry(kind(answer)).or_default() += 1;
        }
        // What the command gave no occasion for happens after it.
        desk.catch_up();
    }

    fn search(&mut self) -> Vec<Answer> {
        let query = self.random.one(&["ab", "ab", "cd", "zz"]);
        let (book, seen) = (self.random.below(2), self.random.below(3));
        let rev = self.stage.books[book].rev();
        let next = (self.random.below(3) == 0).then_some(Next { rev, seen });
        self.story.push(format!("search {query:?} {next:?}"));
        self.stage.desk.search(query, next)
    }

    /// One step of a command that has begun: its answers, what it asks for, and whether it has used
    /// up its second try.
    fn go_on(&mut self) -> (Vec<Answer>, Option<(Passage, bool)>, bool) {
        let chosen = self.random.below(self.begun.len());
        let mut command = self.begun.swap_remove(chosen);
        let (name, asked) = match &command.citing.step {
            Step::Ask => ("ask", None),
            Step::Release(asked) => ("release", Some(asked)),
            Step::Save(asked, _) => ("save", Some(asked)),
            Step::Show(asked, _) => ("show", Some(asked)),
        };
        command.asks += usize::from(name == "ask");
        command.releases += usize::from(name == "release");
        let (place, fb) = (command.place, command.fb);
        self.story.push(format!("{name} {place:?} {fb}"));
        let asked = asked.filter(|asked| !self.entries.contains(&asked.ev));
        self.entries.extend(asked.map(|asked| asked.ev));
        let (mut answers, core) = (vec![], &self.stage.desk.core);
        let again = command.asks > 1 || command.releases > 1;
        let next = command.citing.go(core, &mut |answer| answers.push(answer));
        assert_eq!(answers.len(), usize::from(next.is_none()));
        let next = next.map(|citing| Begun { citing, ..command });
        self.begun.extend(next);
        (answers, Some((place, fb)), again)
    }

    /// Cur at the end of `log`.
    fn cur(&self, log: &[AuditRecord]) -> &(PolicyId, Policy) {
        let published = log.iter().rev().find_map(|record| match record.event {
            AuditEvent::PolicyPublished { ppid } => Some(ppid),
            _ => None,
        });
        let cur = self
            .policies
            .iter()
            .find(|(pid, _)| Some(*pid) == published);
        cur.unwrap()
    }

    /// What a command has recorded after the first `before` records, and that its `answers` show
    /// no more than that. `asked`: the place of a quote, and whether it may come without its page.
    fn check(&self, before: usize, answers: &[Answer], asked: Option<(Passage, bool)>) {
        let log = self.stage.desk.log();
        self.check_executions(&log, before);
        let seen: Vec<Seen> = answers
            .iter()
            .filter_map(|answer| self.seen(&log, answer, asked))
            .collect();
        for seen in &seen {
            self.check_display(&log, before, seen);
        }
        let revs: Vec<RevId> = seen.iter().map(|seen| seen.rev).collect();
        for record in &log[before..] {
            if let AuditEvent::Exec(e) = record.event {
                let silent = e.op == Op::Offline && !revs.contains(&e.obj);
                assert!(!silent, "recorded as shown, but not shown: {record:?}");
            }
        }
    }

    /// Every execution refers to an earlier Allow for the same under the same Cur, which allows it
    /// also as the test reads it.
    fn check_executions(&self, log: &[AuditRecord], before: usize) {
        for (n, record) in log.iter().enumerate().skip(before) {
            let AuditEvent::Exec(e) = record.event else {
                continue;
            };
            let decided = log[..n].iter().find_map(|earlier| match earlier.event {
                AuditEvent::Decide { id, decision } if id == e.decision => Some(decision),
                _ => None,
            });
            let d = decided.expect("an execution without a decision");
            assert_eq!(d.outcome, PolicyDecision::Allow, "{record:?}");
            assert_eq!((d.op, d.ctx, d.obj), (e.op, e.ctx, e.obj), "{record:?}");
            let (ppid, cur) = self.cur(&log[..n]);
            assert_eq!((d.ppid, e.ppid), (*ppid, *ppid), "{record:?}");
            assert!(allows(cur, e.op, e.obj, record.t.0), "{record:?}");
        }
    }

    /// What of a source is to be seen in `answer`; `None` in a refusal.
    fn seen(
        &self,
        log: &[AuditRecord],
        answer: &Answer,
        asked: Option<(Passage, bool)>,
    ) -> Option<Seen> {
        let object = |op| (op, Shown::Object);
        match answer {
            Answer::Fragments { portion, until } => {
                let (rev, mut named) = (portion.rev, vec![]);
                let mut executed = vec![];
                for fragment in &portion.fragments {
                    let (off, len) = (fragment.place.aoff, fragment.place.len);
                    assert_eq!(fragment.text, self.text(rev, off, len));
                    executed.push((Op::Offline, Shown::Range { off, len }));
                    named.extend(fragment.page.clone().map(|page| Named {
                        off: off + fragment.occurrences[0].start as u64,
                        len: 1,
                        pages: vec![page],
                    }));
                }
                executed.extend([object(Op::Storage), object(Op::Index)]);
                Some(Seen {
                    rev,
                    until: Some(until.expect("no end")),
                    ops: vec![Op::Offline, Op::Storage, Op::Index],
                    executed,
                    named,
                    entry: None,
                })
            }
            Answer::Page {
                picture: seen,
                until,
            } => {
                let page = seen.page.page;
                let pages = vec![seen.page.clone()];
                let number = u32::try_from(page.0).unwrap() + 1;
                let drawn = |book: &&Package| seen.raster == picture(book.pdf(), number, 9);
                let book = self.stage.books.iter().find(drawn).expect("no such page");
                Some(Seen {
                    rev: book.rev(),
                    until: Some(until.expect("no end")),
                    ops: vec![Op::Offline, Op::Storage],
                    executed: vec![(Op::Offline, Shown::Page(page.0)), object(Op::Storage)],
                    named: vec![Named {
                        off: 0,
                        len: 0,
                        pages,
                    }],
                    entry: None,
                })
            }
            Answer::Quote { quote, until } => {
                let (place, fb) = asked.unwrap();
                let Quote { text, pages, .. } = quote;
                assert_eq!(quote.place, place);
                assert_eq!(*text, self.text(place.rev, place.aoff, place.len));
                let until = Some(until.expect("no end"));
                Some(self.quoted(log, place, fb, pages.clone(), until))
            }
            Answer::Shared(shared) => {
                let (place, fb) = asked.unwrap();
                let text = self.text(place.rev, place.aoff, place.len);
                let rest = shared.strip_prefix(&format!("{text}\n\n"));
                let labels = rest.expect("another text").split_once("\nص ");
                let labels = labels.map_or(vec![], |(_, labels)| labels.split("، ").collect());
                let pages = labels.iter().map(|label| self.page(place.rev, label));
                Some(self.quoted(log, place, fb, pages.collect(), None))
            }
            Answer::SearchEnd { .. }
            | Answer::Withheld(_)
            | Answer::Done
            | Answer::Unavailable(_) => None,
        }
    }

    /// The quote of `place` on `pages`, at the end of `log`.
    fn quoted(
        &self,
        log: &[AuditRecord],
        place: Passage,
        fb: bool,
        pages: Vec<Page>,
        until: Option<Time>,
    ) -> Seen {
        assert!(fb || !pages.is_empty(), "the page is missing");
        let (rev, off, len) = (place.rev, place.aoff, place.len);
        // The last display of a unit: that of this quote.
        let begin = last_display(log, rev);
        let unit = log[begin..].iter().find_map(|record| match record.event {
            AuditEvent::Exec(e) if e.op == Op::Offline => Some(e.shown),
            _ => None,
        });
        let unit = unit.expect("no execution");
        let recorded = |log: &[AuditRecord], op, shown| {
            log.iter().any(|record| {
                matches!(record.event, AuditEvent::Exec(e) if (e.op, e.obj, e.shown) == (op, rev, shown))
            })
        };
        let mut ops = vec![Op::Offline, Op::Storage];
        let mut executed = vec![(Op::Offline, unit), (Op::Storage, Shown::Object)];
        if recorded(&log[..begin], Op::Cache, unit) {
            // It was saved, and it is displayed only from the database since.
            ops.push(Op::Cache);
            executed.push((Op::Cache, unit));
        }
        // Since the last cleanup of the text its Entry was cut out with a right to that.
        let cleaned = log.iter().rposition(
            |record| matches!(record.event, AuditEvent::Cleanup(cleanup) if cleanup.obj == rev),
        );
        let taken = Shown::Range { off, len };
        let since = &log[cleaned.unwrap_or(0)..];
        assert!(recorded(since, Op::Acquisition, taken), "no acquisition");
        let current = (self.cur(log).0, self.stage.desk.key(), None);
        let released = log.iter().any(|record| match record.event {
            AuditEvent::Release(r) => (r.ppid, Some(r.key_id), r.reason) == current,
            _ => false,
        });
        assert!(released, "no release under Cur");
        let named = (!pages.is_empty()).then_some(Named { off, len, pages });
        Seen {
            rev,
            until,
            ops,
            executed,
            named: named.into_iter().collect(),
            // The request is stored, for its quote was shown.
            entry: Some(self.stage.desk.request(&place, fb).1),
        }
    }

    /// `log` ends with the display of `seen`: a new decision about each operation, Allow every
    /// time, and the execution of just what is seen. All of it is allowed now and, if it stays on
    /// the screen, until its end.
    fn check_display(&self, log: &[AuditRecord], before: usize, seen: &Seen) {
        let (desk, rev) = (&self.stage.desk, seen.rev);
        let now = desk.hand.now();
        assert!(desk.core.opened().is_ok(), "the display is closed");
        let text = desk.store(|store| store.text_revision(rev).unwrap());
        assert!(text.is_some(), "the text is deleted");

        let begin = last_display(log, rev);
        assert!(begin >= before, "nothing is decided about this display");
        let (mut decided, mut executed) = (vec![], vec![]);
        for record in &log[begin..] {
            match record.event {
                AuditEvent::Decide { decision: d, .. } if d.obj == rev => {
                    assert_eq!(record.t, now);
                    decided.push((d.op, d.outcome));
                }
                AuditEvent::Exec(e) if e.obj == rev => {
                    assert!(e.decision.0 >= log[begin].seq, "by an earlier decision");
                    executed.push((e.op, e.shown));
                }
                _ => {}
            }
        }
        let allowed = seen.ops.iter().map(|op| (*op, PolicyDecision::Allow));
        assert_eq!(decided, allowed.collect::<Vec<_>>());
        assert_eq!(executed, seen.executed);

        let cur = &self.cur(log).1;
        assert!(seen.until.is_none_or(|until| until > now));
        let on_screen = |m: &u64| now.0 < *m && seen.until.is_some_and(|until| *m < until.0);
        let changes = changes(cur).into_iter().filter(on_screen);
        for m in std::iter::once(now.0).chain(changes) {
            for op in &seen.ops {
                assert!(allows(cur, *op, rev, m), "{op:?} at {m}");
            }
            for named in &seen.named {
                self.check_pages(cur, rev, named, m);
            }
            if let Some(entry) = seen.entry {
                assert!(allows(cur, Op::Citation, rev, m), "citation at {m}");
                let mut revoked = cur.rve.iter().filter(|(_, since)| since.0 <= m);
                assert!(revoked.all(|(ev, _)| *ev != entry), "the Entry at {m}");
            }
        }
    }

    /// At `m` the Anchors in force put every scalar of `named` on one of its pages, and each of
    /// these pages has its numbers by them.
    fn check_pages(&self, cur: &Policy, rev: RevId, named: &Named, m: u64) {
        let mut anchors = self.book(rev).anchors().to_vec();
        anchors.retain(|a| !cur.rva.iter().any(|(aid, t)| *aid == a.aid && t.0 <= m));
        anchors.retain(|a| named.pages.iter().any(|page| page.page == a.page));
        for at in named.off..named.off + named.len {
            let covered = anchors.iter().any(|a| a.off <= at && at < a.off + a.len);
            assert!(covered, "the page of the scalar {at} at {m}");
        }
        for page in &named.pages {
            let on_it = anchors.iter().filter(|a| a.page == page.page);
            let labels: Vec<String> = on_it.map(|a| a.label.iter().collect()).collect();
            let known = page.labels.iter().all(|label| labels.contains(label));
            assert!(known && !page.labels.is_empty(), "{page:?} at {m}");
        }
    }

    fn book(&self, rev: RevId) -> &Package {
        let book = self.stage.books.iter().find(|book| book.rev() == rev);
        book.unwrap()
    }

    fn text(&self, rev: RevId, off: u64, len: u64) -> String {
        let [off, len] = [off, len].map(|n| usize::try_from(n).unwrap());
        let text = self.book(rev).text().chars();
        text.skip(off).take(len).collect()
    }

    /// The page with this printed number.
    fn page(&self, rev: RevId, label: &str) -> Page {
        let anchors = self.book(rev).anchors().iter();
        let mut of_it = anchors.filter(|a| a.label.iter().copied().eq(label.chars()));
        Page {
            page: of_it.next().expect("no such label").page,
            labels: vec![label.to_owned()],
        }
    }
}

/// A command for the quote of `place`, and how often it has come to these steps.
struct Begun {
    place: Passage,
    fb: bool,
    citing: Citing,
    asks: usize,
    releases: usize,
}

/// What an answer shows of the text `rev`.
struct Seen {
    rev: RevId,
    /// `None` if it is not on the screen: a quote to send.
    until: Option<Time>,
    /// The operations and the executions of the display.
    ops: Vec<Op>,
    executed: Vec<(Op, Shown)>,
    named: Vec<Named>,
    /// The Entry of a quote.
    entry: Option<EvId>,
}

/// The pages that are named for `len` scalars of the text from `off`.
struct Named {
    off: u64,
    len: u64,
    pages: Vec<Page>,
}

/// Where the last display of the text `rev` begins in `log`: with the decision about offline.
fn last_display(log: &[AuditRecord], rev: RevId) -> usize {
    let offline = |record: &AuditRecord| {
        matches!(record.event, AuditEvent::Decide { decision: d, .. }
            if (d.op, d.obj) == (Op::Offline, rev))
    };
    log.iter().rposition(offline).expect("nothing is decided")
}

fn addressed(policy: Policy) -> (PolicyId, Policy) {
    (PolicyId(write_policy(&policy).address), policy)
}

/// Whether `policy` is in force at `m` and allows `op` with `rev`: it is not revoked, a rule in
/// force on a standing basis allows that, and none in force denies it.
fn allows(policy: &Policy, op: Op, rev: RevId, m: u64) -> bool {
    let of_it = |rule: &&Rule| {
        let obj = match &rule.obj {
            Pat::Any => true,
            Pat::OneOf(revs) => revs.contains(&rev),
        };
        obj && rule.op == op && rule.from.0 <= m && m < rule.until.0
    };
    let rules: Vec<&Rule> = policy.rules.iter().filter(of_it).collect();
    let standing = |rule: &&Rule| {
        let mut revoked = policy.rvb.iter();
        !revoked.any(|(basis, since)| *basis == rule.basis && since.0 <= m)
    };
    policy.iss.0 <= m
        && m < policy.iss.0 + policy.delta
        && !policy
            .rvo
            .iter()
            .any(|(obj, since)| *obj == rev && since.0 <= m)
        && !rules.iter().any(|rule| rule.eff == Effect::Deny)
        && rules.iter().any(standing)
}

/// Every moment at which `policy` may begin or cease to allow something.
fn changes(policy: &Policy) -> Vec<u64> {
    let mut moments = vec![policy.iss.0 + policy.delta];
    moments.extend(policy.rules.iter().flat_map(|r| [r.from.0, r.until.0]));
    moments.extend(policy.rvb.iter().map(|(_, since)| since.0));
    moments.extend(policy.rvo.iter().map(|(_, since)| since.0));
    moments.extend(policy.rve.iter().map(|(_, since)| since.0));
    moments.extend(policy.rva.iter().map(|(_, since)| since.0));
    moments
}

fn kind(answer: &Answer) -> String {
    match answer {
        Answer::Fragments { portion, .. } if portion.fragments.is_empty() => "nothing found".into(),
        Answer::Fragments { .. } => "fragments".into(),
        Answer::SearchEnd { .. } => "the end of a search".into(),
        Answer::Page { .. } => "page".into(),
        Answer::Quote { quote, .. } if quote.pages.is_empty() => "quote without its page".into(),
        Answer::Quote { .. } => "quote".into(),
        Answer::Shared(_) => "shared".into(),
        other => format!("{other:?}"),
    }
}

/// The kinds of the answers in the runs with these seeds, and how often each was given.
fn run(seeds: std::ops::Range<u64>) -> BTreeMap<String, usize> {
    let mut told = BTreeMap::new();
    for seed in seeds {
        let mut world = World::new(seed);
        for _ in 0..60 {
            world.step();
        }
        for (kind, times) in std::mem::take(&mut world.told) {
            *told.entry(kind).or_default() += times;
        }
    }
    told
}

#[test]
fn nothing_is_shown_without_the_recorded_allow_whatever_happens_before_and_meanwhile() {
    let told = std::thread::scope(|s| {
        let runs: Vec<_> = (0..4)
            .map(|n| s.spawn(move || run(15 * n..15 * n + 15)))
            .collect();
        let mut told: BTreeMap<String, usize> = BTreeMap::new();
        for (kind, times) in runs.into_iter().flat_map(|run| run.join().unwrap()) {
            *told.entry(kind).or_default() += times;
        }
        told
    });
    // Otherwise the runs say nothing.
    let times = |kind: &str| told.get(kind).copied().unwrap_or(0);
    for kind in [
        "fragments",
        "nothing found",
        "page",
        "quote",
        "quote without its page",
        "shared",
    ] {
        assert!(times(kind) > 30, "{kind}: {told:#?}");
    }
    for kind in [
        "Unavailable(Denied)",
        "Unavailable(Revoked)",
        "Unavailable(Stale)",
        "Unavailable(Unknown)",
        "Withheld(Quote(EvidenceRevoked))",
        "Withheld(Quote(PermissionRevoked))",
        "Withheld(Quote(UnverifiedPage))",
        "Withheld(Unit(StalePolicy))",
    ] {
        assert!(times(kind) > 0, "{kind}: {told:#?}");
    }
}

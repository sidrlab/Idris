// SPDX-License-Identifier: MPL-2.0
//! A core whose display is open, for the tests of the commands.

use std::sync::{Arc, Mutex, OnceLock, TryLockError, Weak, mpsc};
use std::time::Duration;

use idris_codec::write_policy;
use idris_core::{Digest, EvId, Lang, Op, RevId, Time};
use idris_evidence_core::{Effect, Policy};
use idris_package::Package;
use idris_pdf::Raster;
use idris_storage::{AuditEvent, AuditRecord, Import, Passage, Requested, Shown, Store};

use super::Hand;
use super::common::{CTX, FOREVER, TempDir, rule, with_rules};
use super::vault::Vault;
use crate::quote::{Citing, Step};
use crate::start::Core;
use crate::{Answer, Bundle, Closed, Next};

pub(super) const DAY: u64 = 24 * 60 * 60_000;
/// The moment of most tests.
pub(super) const T: u64 = 100 * DAY;
/// The end of a policy issued at [`T`].
pub(super) const END: u64 = T + 30 * DAY;
/// `rus` of docs/specs/codec.md, in which the interface is.
const RUSSIAN: Lang = Lang(u64::from_be_bytes(*b"\0\0\0\0\0rus"));
/// The operations of a search and of a page.
pub(super) const SHOW: [Op; 3] = [Op::Offline, Op::Storage, Op::Index];
/// The operations of a search and of a quote.
pub(super) const CITE: [Op; 6] = [
    Op::Acquisition,
    Op::Storage,
    Op::Cache,
    Op::Index,
    Op::Offline,
    Op::Citation,
];

/// Π from `iss` for 30 days that allows `ops` with each of `books`.
pub(super) fn policy(iss: u64, books: &[&Package], ops: &[Op]) -> Policy {
    let pairs = books
        .iter()
        .flat_map(|b| ops.iter().map(|op| (b.rev(), *op)));
    let rules = (1..).zip(pairs);
    let allow = |(rid, (rev, op))| rule(rid, Effect::Allow, op, rev, FOREVER);
    with_rules(iss, 30 * DAY, rules.map(allow).collect())
}

type Event = Box<dyn FnOnce() + Send>;

/// Something that happens once, in the middle of a command.
#[derive(Clone, Default)]
pub(super) struct Hook(Arc<Mutex<Option<Event>>>);

impl Hook {
    pub(super) fn set(&self, event: impl FnOnce() + Send + 'static) {
        *self.0.lock().unwrap() = Some(Box::new(event));
    }

    pub(super) fn fire(&self) {
        let event = self.0.lock().unwrap().take();
        if let Some(event) = event {
            event();
        }
    }
}

pub(super) struct Desk {
    _dir: Option<TempDir>,
    pub(super) hand: Hand,
    pub(super) core: Arc<Core>,
    pub(super) vault: Vault,
    clock: Hook,
    drawing: Hook,
}

/// What the pdf process of a [`Desk`] draws: the picture shows what was asked for.
pub(super) fn picture(pdf: &[u8], page: u32, width: u32) -> Raster {
    Raster {
        width,
        height: page,
        rgba: pdf.to_vec(),
    }
}

/// A core at [`T`] whose app has brought `policy` and the first of `books`; the others are
/// stored too.
pub(super) fn desk(policy: &Policy, books: &[&Package]) -> Desk {
    let dir = TempDir::new("desk");
    let desk = desk_in(&dir, policy, books);
    Desk {
        _dir: Some(dir),
        ..desk
    }
}

/// As [`desk`], with the database in `dir`.
pub(super) fn desk_in(dir: &TempDir, policy: &Policy, books: &[&Package]) -> Desk {
    let (hand, vault) = (Hand::at(T), Vault::default());
    let (clock, drawing) = (Hook::default(), Hook::default());
    let (at_reading, at_drawing, now) = (clock.clone(), drawing.clone(), hand.clone());
    let commands = Arc::new(OnceLock::<Weak<Core>>::new());
    let asked = commands.clone();
    let core = Core::new(
        Box::new(move || {
            // Otherwise the moment would be of before the wait for the database.
            let core = asked.get().and_then(Weak::upgrade);
            assert!(
                core.is_none_or(|core| taken(&core)),
                "the clock is read too early"
            );
            at_reading.fire();
            now.now()
        }),
        Box::new(move |pdf, page, width| {
            at_drawing.fire();
            Ok(picture(pdf, page, width))
        }),
        Box::new(vault.clone()),
        Bundle {
            policy: policy.clone(),
            package: books[0].clone(),
        },
    );
    let mut store = core.open(&dir.db()).unwrap();
    core.pass(&mut store);
    for book in &books[1..] {
        let answer = store.import_package(|| Time(T), &CTX, book).unwrap();
        assert_eq!(answer, Import::Imported);
    }
    assert!(core.store.set(Mutex::new(store)).is_ok());
    let core = Arc::new(core);
    commands.set(Arc::downgrade(&core)).unwrap();
    Desk {
        _dir: None,
        hand,
        core,
        vault,
        clock,
        drawing,
    }
}

impl Desk {
    pub(super) fn store<R>(&self, f: impl FnOnce(&mut Store) -> R) -> R {
        f(&mut self.core.store.get().unwrap().lock().unwrap())
    }

    pub(super) fn close(&self, why: Closed) {
        close(&self.core, why);
    }

    /// What `command` answers while a pass has the database: a closed display does not wait.
    pub(super) fn during_a_pass<R: Send>(&self, command: impl FnOnce() -> R + Send) -> R {
        let pass = self.core.store.get().unwrap().lock().unwrap();
        std::thread::scope(|s| {
            let (tell, told) = mpsc::channel();
            s.spawn(move || tell.send(command()));
            let answer = told.recv_timeout(Duration::from_secs(10));
            drop(pass);
            answer.expect("the command waits for the database")
        })
    }

    /// Do `event` when the clock is read for the next time. In a display that is after the
    /// start of its transition.
    pub(super) fn at_the_next_reading(&self, event: impl FnOnce(&Core) + Send + 'static) {
        let core = self.core.clone();
        self.clock.set(move || event(&core));
    }

    /// Do `event` while the next page is drawn. The database has to be free then.
    pub(super) fn while_drawing(&self, event: impl FnOnce(&Core) + Send + 'static) {
        let core = self.core.clone();
        self.drawing.set(move || {
            assert!(!taken(&core), "the database waits for the drawing");
            event(&core);
        });
    }

    /// Do what was to happen in the middle of a command and has not happened.
    pub(super) fn catch_up(&self) {
        for hook in [&self.clock, &self.drawing, &self.vault.asked] {
            hook.fire();
        }
    }

    /// Put the answers into `answers`. Content has to come while the database is taken: no new
    /// policy comes before it then (docs/specs/security.md, Д5).
    fn into<'a>(&'a self, answers: &'a mut Vec<Answer>) -> impl FnMut(Answer) + 'a {
        |answer| {
            use Answer::{Fragments, Page, Quote, Shared};
            if let Fragments { .. } | Page { .. } | Quote { .. } | Shared(_) = answer {
                assert!(taken(&self.core), "{answer:?}");
            }
            answers.push(answer);
        }
    }

    pub(super) fn search(&self, query: &str, next: Option<Next>) -> Vec<Answer> {
        let mut answers = vec![];
        self.core.search(query, next, self.into(&mut answers));
        answers
    }

    pub(super) fn page(&self, rev: RevId, page: u64, width: u32) -> Answer {
        let mut answers = vec![];
        let page = idris_core::PageIdx(page);
        self.core.page(rev, page, width, self.into(&mut answers));
        one(answers)
    }

    pub(super) fn replace_key(&self) -> Answer {
        let mut answers = vec![];
        self.core.replace_key(|answer| answers.push(answer));
        one(answers)
    }

    pub(super) fn quote(&self, place: &Passage, fb: bool) -> Answer {
        let mut answers = vec![];
        self.core.quote(*place, fb, self.into(&mut answers));
        one(answers)
    }

    pub(super) fn share(&self, place: &Passage, fb: bool) -> Answer {
        let mut answers = vec![];
        self.core.share(*place, fb, self.into(&mut answers));
        one(answers)
    }

    /// The quote of `place` with its page, where `meanwhile` is done before each step.
    pub(super) fn quote_while(&self, place: &Passage, meanwhile: impl FnMut(&Step)) -> Answer {
        self.go_on(Citing::new(*place, false), meanwhile)
    }

    /// The answer to which `citing` comes, where `meanwhile` is done before each step.
    pub(super) fn go_on(&self, citing: Citing, mut meanwhile: impl FnMut(&Step)) -> Answer {
        let (mut answers, mut next, mut steps) = (vec![], Some(citing), 0);
        while let Some(citing) = next {
            steps += 1;
            assert!(steps < 100, "the command does not end");
            meanwhile(&citing.step);
            next = citing.go(&self.core, &mut self.into(&mut answers));
        }
        one(answers)
    }

    /// The request of `place` that is stored, or that is stored now: its number and the Entry.
    pub(super) fn request(&self, place: &Passage, fb: bool) -> (Digest, EvId) {
        let (now, new) = (self.hand.now(), Digest([9; 32]));
        let answer = self.store(|store| store.request(|| now, place, fb, RUSSIAN, new));
        match answer.unwrap() {
            Requested::Stored { rqid, ev, .. } => (rqid, ev),
            other => panic!("{other:?}"),
        }
    }

    /// Cur is `policy` from now on.
    pub(super) fn publish(&self, policy: &Policy) {
        self.store(|store| publish(store, self.hand.now().0, policy));
    }

    /// As [`Desk::publish`], and the cleanup after it.
    pub(super) fn clean_up(&self, policy: &Policy) {
        self.publish(policy);
        self.cleanup();
    }

    /// The cleanup by Cur.
    pub(super) fn cleanup(&self) {
        self.store(|store| {
            let ctx = store.context().unwrap();
            store.cleanup(|| self.hand.now(), &ctx).unwrap();
        });
    }

    /// How many units were signed.
    pub(super) fn releases(&self) -> usize {
        let log = self.log();
        let release = |record: &&AuditRecord| matches!(record.event, AuditEvent::Release(_));
        log.iter().filter(release).count()
    }

    /// How many Entries were cut out of a text.
    pub(super) fn acquired(&self) -> usize {
        let executed = self.executed(0);
        executed
            .iter()
            .filter(|(op, ..)| *op == Op::Acquisition)
            .count()
    }

    /// The key_id of the current key.
    pub(super) fn key(&self) -> Option<Digest> {
        let key = self.store(|store| store.current_release_key().unwrap());
        key.map(|key| key.key_id)
    }

    pub(super) fn log(&self) -> Vec<AuditRecord> {
        self.store(|store| store.audit_records().unwrap())
    }

    /// What was executed after the record number `from` of the log.
    pub(super) fn executed(&self, from: usize) -> Vec<(Op, RevId, Shown)> {
        let executed = self.log().into_iter().skip(from).filter_map(|record| {
            let AuditEvent::Exec(e) = record.event else {
                return None;
            };
            Some((e.op, e.obj, e.shown))
        });
        executed.collect()
    }
}

fn one(mut answers: Vec<Answer>) -> Answer {
    assert_eq!(answers.len(), 1, "{answers:?}");
    answers.remove(0)
}

/// Whether the database is taken at this moment.
pub(super) fn taken(core: &Core) -> bool {
    let store = core.store.get().unwrap().try_lock();
    matches!(store, Err(TryLockError::WouldBlock))
}

pub(super) fn close(core: &Core, why: Closed) {
    core.view.lock().unwrap().set(Some(why), false);
}

pub(super) fn publish(store: &mut Store, t: u64, policy: &Policy) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    tr.publish_policy(&write_policy(policy), 0).unwrap();
    tr.commit().unwrap();
}

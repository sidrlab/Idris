// SPDX-License-Identifier: MPL-2.0
//! The steps of the start and what is done when one of them does not go through
//! (docs/specs/book-package.md «Обязательства вызывающей стороны», 1 and 2).

use std::path::Path;
use std::sync::{Arc, mpsc};
use std::time::Duration;

use idris_codec::write_policy;
use idris_core::{PageIdx, Time};
use idris_evidence_core::{Pat, Policy};
use idris_package::Package;
use idris_pdf::{PdfError, Raster};
use idris_storage::{LATEST_SCHEMA, Passage, Store};
use rusqlite::Connection;

use super::common::{CTX, FOREVER, TempDir, ev, package, storage_policy};
use super::desk::{self, picture, taken};
use super::vault::Vault;
use super::{Hand, Told};
use crate::start::{Core, pause};
use crate::{Answer, App, Bundle, Clock, Closed, Notice};

const MINUTE: u64 = 60_000;
const DAY: u64 = 24 * 60 * MINUTE;
/// ε of P1 (docs/specs/security.md, question 3).
const EPS: u64 = DAY;
/// The moment of most tests.
const T: u64 = 100 * DAY;

const CLOSED: Notice = Notice::Closed(Closed::Unchecked);
const CLOCK: Notice = Notice::Closed(Closed::Clock);

fn book(name: &str) -> Package {
    package(name, name.as_bytes(), name, &[(0, 1)])
}

/// Π from `iss` for 30 days that allows to store these books until the moments beside them.
fn policy(iss: u64, books: &[(&Package, u64)]) -> Policy {
    let texts: Vec<_> = books.iter().map(|(b, until)| (b.rev(), *until)).collect();
    storage_policy(iss, 30 * DAY, &texts, &[])
}

fn publish(store: &mut Store, t: u64, policy: &Policy) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    tr.publish_policy(&write_policy(policy), 0).unwrap();
    tr.commit().unwrap();
}

/// The database that an earlier run has left: under `cur` the books `books` are stored.
fn left_behind(dir: &TempDir, t: u64, cur: &Policy, books: &[&Package]) {
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, t, cur);
    for book in books {
        store.import_package(|| Time(t), &CTX, book).unwrap();
    }
}

fn has(store: &Store, book: &Package) -> bool {
    store.text_revision(book.rev()).unwrap().is_some()
}

/// Change the schema of the closed database.
fn alter(db: &Path, sql: &str) {
    Connection::open(db).unwrap().execute_batch(sql).unwrap();
}

fn draw(pdf: &[u8], page: u32, width: u32) -> Result<Raster, PdfError> {
    Ok(picture(pdf, page, width))
}

/// The core of an app that brings `policy` and `package`, and what its watcher is told after
/// [`Closed::Starting`].
fn core(clock: Clock, policy: &Policy, package: &Package) -> (Core, Told) {
    let (policy, package) = (policy.clone(), package.clone());
    let core = Core::new(
        clock,
        Box::new(draw),
        Box::new(Vault::default()),
        Bundle { policy, package },
    );
    let told = Told::default();
    core.view.lock().unwrap().watch(told.watcher());
    assert_eq!(told.take(), [Notice::Closed(Closed::Starting)]);
    (core, told)
}

#[test]
fn first_start_publishes_the_policy_then_imports_the_package_and_opens_the_display() {
    let (dir, book) = (TempDir::new("first"), book("book"));
    let (core, told) = core(Hand::at(T).clock(), &policy(T, &[(&book, FOREVER)]), &book);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(told.take(), []);
    assert_eq!(core.pass(&mut store), None);
    assert_eq!(told.take(), [Notice::Open]);
    assert_eq!(store.current_policy().unwrap().unwrap().iss, Time(T));
    assert!(has(&store, &book));
}

#[test]
fn open_database_of_another_process_is_busy() {
    let (dir, book) = (TempDir::new("busy"), book("book"));
    let _other = Store::open(&dir.db()).unwrap();
    let (core, told) = core(Hand::at(T).clock(), &policy(T, &[]), &book);
    assert!(core.open(&dir.db()).is_none());
    assert_eq!(told.take(), [Notice::Closed(Closed::Busy)]);
}

#[test]
fn database_that_does_not_open_is_named_so() {
    let book = book("book");
    let newer = format!("PRAGMA user_version = {}", LATEST_SCHEMA + 1);
    for (name, sql) in [("foreign", "CREATE TABLE a (b)"), ("newer", &newer)] {
        let dir = TempDir::new(name);
        if name == "newer" {
            drop(Store::open(&dir.db()).unwrap());
        }
        alter(&dir.db(), sql);
        let (core, told) = core(Hand::at(T).clock(), &policy(T, &[]), &book);
        assert!(core.open(&dir.db()).is_none(), "{name}");
        assert_eq!(told.take(), [Notice::Closed(Closed::Database)], "{name}");
    }
}

#[test]
fn clock_behind_the_watermark_at_any_step_closes_the_display_until_it_has_caught_up() {
    let book = book("book");
    for step in 0..=4 {
        let dir = TempDir::new("clock");
        let mut store = Store::open(&dir.db()).unwrap();
        store.begin(|| Time(T)).unwrap().commit().unwrap();
        // Only this step finds the clock behind: the others would not notice.
        let mut moments = vec![T; step];
        moments.push(T - 1);
        let hand = Hand::at(T);
        let clock = hand.clock_after(&moments);
        let (core, told) = core(clock, &policy(T, &[(&book, FOREVER)]), &book);
        let again = core.pass(&mut store);
        if step == 4 {
            // There are four steps, so no reading was behind.
            assert_eq!((again, told.take()), (None, vec![Notice::Open]));
            continue;
        }
        assert_eq!(again, Some(Time(T + MINUTE)), "{step}");
        assert_eq!(told.take(), [CLOCK], "{step}");
        hand.set(T - 1);
        assert_eq!(core.pass(&mut store), Some(Time(T - 1 + MINUTE)), "{step}");
        assert_eq!(told.take(), [], "{step}");
        hand.set(T);
        assert_eq!(core.pass(&mut store), None, "{step}");
        assert_eq!(told.take(), [Notice::Open], "{step}");
        assert!(has(&store, &book), "{step}");
    }
}

#[test]
fn policy_of_the_app_that_is_refused_closes_the_display_and_cur_still_cleans() {
    let (dir, new) = (TempDir::new("refused"), book("new"));
    let (ended, ending) = (book("ended"), book("ending"));
    let mut cur = policy(T - 10, &[(&ended, T - 1), (&ending, T + 5)]);
    cur.rve = vec![(ev(1), Time(T))];
    left_behind(&dir, T - 10, &cur, &[&ended, &ending]);
    // It drops a revocation of Cur (S9).
    let hand = Hand::at(T);
    let (core, told) = core(hand.clock(), &policy(T, &[(&new, FOREVER)]), &new);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(T + 5)));
    assert_eq!(told.take(), [CLOSED]);
    assert_eq!(store.current_policy().unwrap().unwrap().iss, Time(T - 10));
    let stored = |store: &Store| [&ended, &ending, &new].map(|b| has(store, b));
    assert_eq!(stored(&store), [false, true, false]);
    hand.set(T + 5);
    assert_eq!(core.pass(&mut store), None);
    assert_eq!(told.take(), []);
    assert_eq!(stored(&store), [false, false, false]);
}

#[test]
fn policy_from_the_future_is_tried_again_when_the_clock_allows_it() {
    let (dir, old, new) = (TempDir::new("future"), book("old"), book("new"));
    let cur = policy(T - 10, &[(&old, T - 1)]);
    left_behind(&dir, T - 10, &cur, &[&old]);
    let (hand, iss) = (Hand::at(T), T + EPS + 1);
    let (core, told) = core(hand.clock(), &policy(iss, &[(&new, FOREVER)]), &new);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(iss - EPS)));
    assert_eq!(told.take(), [CLOSED]);
    assert!(!has(&store, &old) && !has(&store, &new));
    // Now it is accepted, but it is not in force yet, and the package has to wait.
    hand.set(iss - EPS);
    assert_eq!(core.pass(&mut store), Some(Time(iss)));
    assert_eq!(told.take(), [Notice::Open]);
    assert_eq!(store.current_policy().unwrap().unwrap().iss, Time(iss));
    assert!(!has(&store, &new));
    hand.set(iss);
    assert_eq!(core.pass(&mut store), None);
    assert!(has(&store, &new));
}

#[test]
fn next_pass_is_at_the_first_of_the_moments_of_the_cleanup_and_the_retry() {
    let (dir, new) = (TempDir::new("moments"), book("new"));
    let (ending, later) = (book("ending"), book("later"));
    let cur = policy(T - 10, &[(&ending, T + 5), (&later, T + 50)]);
    left_behind(&dir, T - 10, &cur, &[&ending, &later]);
    let (hand, iss) = (Hand::at(T), T + 10 + EPS);
    let (core, _) = core(hand.clock(), &policy(iss, &[(&new, FOREVER)]), &new);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(T + 5)));
    hand.set(T + 5);
    assert_eq!(core.pass(&mut store), Some(Time(T + 10)));
}

#[test]
fn clock_that_falls_behind_after_a_cleanup_does_not_put_off_the_next_one() {
    let (dir, ending, new) = (TempDir::new("ahead"), book("ending"), book("new"));
    let books = [(&ending, T + 5), (&new, FOREVER)];
    left_behind(&dir, T - 10, &policy(T - 10, &books), &[&ending]);
    // The publication and the cleanup are at T, the import finds the clock behind.
    let clock = Hand::at(T - 1).clock_after(&[T; 2]);
    let (core, told) = core(clock, &policy(T, &books), &new);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(T + 5)));
    assert_eq!(told.take(), [CLOCK]);
}

#[test]
fn rights_of_the_user_of_this_device_keep_a_text_and_let_the_package_in() {
    let (dir, old, new) = (TempDir::new("user"), book("old"), book("new"));
    left_behind(&dir, T - 10, &policy(T - 10, &[(&old, FOREVER)]), &[&old]);
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(T - 10)).unwrap();
    tr.add_release_key(&[1; 32]).unwrap();
    tr.commit().unwrap();
    let mut bundled = policy(T, &[(&old, FOREVER), (&new, FOREVER)]);
    for rule in &mut bundled.rules {
        rule.subj = Pat::OneOf(vec![store.context().unwrap().subj]);
    }
    let (core, _) = core(Hand::at(T).clock(), &bundled, &new);
    core.pass(&mut store);
    assert_eq!([&old, &new].map(|b| has(&store, b)), [true, true]);
}

/// The text goes even if the process is stopped during the import.
#[test]
fn text_that_the_policy_of_the_app_does_not_allow_is_deleted_before_the_import() {
    let (dir, old, new) = (TempDir::new("before"), book("old"), book("new"));
    left_behind(&dir, T - 10, &policy(T - 10, &[(&old, FOREVER)]), &[&old]);
    alter(
        &dir.db(),
        "CREATE TRIGGER alone BEFORE INSERT ON text_revision \
         WHEN EXISTS (SELECT 1 FROM text_revision) \
         BEGIN SELECT RAISE(ABORT, 'not alone'); END",
    );
    let (core, _) = core(Hand::at(T).clock(), &policy(T, &[(&new, FOREVER)]), &new);
    let mut store = core.open(&dir.db()).unwrap();
    core.pass(&mut store);
    assert_eq!([&old, &new].map(|b| has(&store, b)), [false, true]);
}

#[test]
fn package_does_not_wait_for_a_policy_that_has_ended() {
    let (dir, book) = (TempDir::new("ended"), book("book"));
    let ended = policy(T - 30 * DAY, &[(&book, FOREVER)]);
    let (core, told) = core(Hand::at(T).clock(), &ended, &book);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), None);
    assert_eq!(told.take(), [Notice::Open]);
    assert!(!has(&store, &book));
}

#[test]
fn policy_of_the_app_that_is_not_newer_leaves_cur_and_the_display_opens() {
    for iss in [T - 1, T] {
        let (dir, book) = (TempDir::new("not-newer"), book("book"));
        let cur = policy(T, &[(&book, FOREVER)]);
        left_behind(&dir, T, &cur, &[]);
        let (core, told) = core(Hand::at(T).clock(), &policy(iss, &[]), &book);
        let mut store = core.open(&dir.db()).unwrap();
        assert_eq!(core.pass(&mut store), None);
        assert_eq!(told.take(), [Notice::Open]);
        assert!(has(&store, &book), "by Cur, not by the policy of the app");
    }
}

/// A cleanup fails when it has a text to delete.
const DELETION_FAILS: &str = "CREATE TRIGGER broken BEFORE DELETE ON text_revision \
                              BEGIN SELECT RAISE(ABORT, 'broken'); END";

#[test]
fn failed_cleanup_closes_the_display_for_a_day_and_nothing_is_imported() {
    let (dir, old, new) = (TempDir::new("cleanup"), book("old"), book("new"));
    left_behind(&dir, T - 10, &policy(T - 10, &[(&old, T)]), &[&old]);
    alter(&dir.db(), DELETION_FAILS);
    let hand = Hand::at(T);
    let (core, told) = core(hand.clock(), &policy(T, &[(&new, FOREVER)]), &new);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(T + DAY)));
    assert_eq!(told.take(), [CLOSED]);
    assert!(has(&store, &old) && !has(&store, &new));

    drop(store);
    alter(&dir.db(), "DROP TRIGGER broken");
    hand.set(T + DAY);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), None);
    assert_eq!(told.take(), [Notice::Open]);
    assert!(!has(&store, &old) && has(&store, &new));
}

#[test]
fn failed_cleanup_after_the_import_closes_the_display_too() {
    let (dir, old, new) = (TempDir::new("second"), book("old"), book("new"));
    let end = T + 2;
    left_behind(&dir, T - 10, &policy(T - 10, &[(&old, FOREVER)]), &[&old]);
    alter(&dir.db(), DELETION_FAILS);
    // The right to the old text ends after the import: publication, cleanup, import.
    let clock = Hand::at(end).clock_after(&[T; 3]);
    let bundled = policy(T, &[(&old, end), (&new, FOREVER)]);
    let (core, told) = core(clock, &bundled, &new);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(end + DAY)));
    assert_eq!(told.take(), [CLOSED]);
    assert!(has(&store, &old) && has(&store, &new));
}

#[test]
fn failed_import_leaves_the_display_open_and_the_cleanup_after_it_is_done() {
    let (dir, old, new) = (TempDir::new("import"), book("old"), book("new"));
    let (ends, stays) = (book("ends"), T + 50);
    let cur = policy(T - 10, &[(&old, FOREVER), (&ends, FOREVER)]);
    left_behind(&dir, T - 10, &cur, &[&old, &ends]);
    alter(
        &dir.db(),
        "CREATE TRIGGER broken BEFORE INSERT ON text_revision \
         BEGIN SELECT RAISE(ABORT, 'broken'); END",
    );
    let clock = Hand::at(T + 2).clock_after(&[T; 3]);
    let bundled = policy(T, &[(&old, stays), (&ends, T + 2), (&new, FOREVER)]);
    let (core, told) = core(clock, &bundled, &new);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(stays)));
    assert_eq!(told.take(), [Notice::Open]);
    assert_eq!(
        [&old, &ends, &new].map(|b| has(&store, b)),
        [true, false, false]
    );
}

#[test]
fn package_that_cur_does_not_allow_is_not_stored_and_the_display_opens() {
    let (dir, book) = (TempDir::new("denied"), book("book"));
    let (core, told) = core(Hand::at(T).clock(), &policy(T, &[]), &book);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), None);
    assert_eq!(told.take(), [Notice::Open]);
    assert!(!has(&store, &book));
}

#[test]
fn text_whose_right_has_ended_is_deleted_on_time_and_the_watcher_is_told() {
    let (dir, book) = (TempDir::new("schedule"), book("book"));
    let hand = Hand::at(T);
    let (core, told) = core(hand.clock(), &policy(T, &[(&book, T + 5)]), &book);
    let mut store = core.open(&dir.db()).unwrap();
    assert_eq!(core.pass(&mut store), Some(Time(T + 5)));
    assert_eq!(told.take(), [Notice::Open]);
    hand.set(T + 4);
    assert_eq!(core.pass(&mut store), Some(Time(T + 5)));
    assert_eq!(told.take(), []);
    assert!(has(&store, &book));
    hand.set(T + 5);
    assert_eq!(core.pass(&mut store), None);
    assert_eq!(told.take(), [Notice::Changed]);
    assert!(!has(&store, &book));
}

#[test]
fn clock_is_looked_at_once_a_minute_at_least() {
    let ms = Duration::from_millis;
    assert_eq!(pause(Time(T), Time(T + 5)), ms(5));
    assert_eq!(pause(Time(T), Time(T + MINUTE)), ms(MINUTE));
    assert_eq!(pause(Time(T), Time(T + MINUTE + 1)), ms(MINUTE));
}

#[test]
fn schedule_waits_until_the_clock_has_come_to_the_moment() {
    let (hand, wake) = (Hand::at(T), T + 20);
    let (core, _) = core(hand.clock(), &policy(T, &[]), &book("book"));
    let later = hand.clone();
    std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(50));
        later.set(wake);
    });
    core.wait(Time(wake));
    assert_eq!(hand.now(), Time(wake));
}

/// So a command that has waited for the pass does not find the state of before it.
#[test]
fn display_opens_before_the_pass_gives_the_database_back() {
    let (dir, book) = (TempDir::new("held"), book("book"));
    let (core, told) = core(Hand::at(T).clock(), &policy(T, &[(&book, FOREVER)]), &book);
    let core = Arc::new(core);
    let (watched, mut tell) = (Arc::downgrade(&core), told.watcher());
    core.view.lock().unwrap().watch(Box::new(move |notice| {
        if notice == Notice::Open {
            assert!(taken(&watched.upgrade().unwrap()));
        }
        tell(notice);
    }));
    core.run(&dir.db());
    let starting = Notice::Closed(Closed::Starting);
    assert_eq!(told.take(), [starting, Notice::Open]);
}

/// An app with a watcher, whose notices come out of the receiver.
fn started(
    dir: &TempDir,
    hand: &Hand,
    policy: Policy,
    package: Package,
) -> (App, mpsc::Receiver<Notice>) {
    let bundle = Bundle { policy, package };
    let keys = Box::new(Vault::default());
    let app = App::start(dir.db(), hand.clock(), Box::new(draw), keys, bundle).unwrap();
    let (tell, told) = mpsc::channel();
    app.watch(move |notice| tell.send(notice).unwrap());
    (app, told)
}

/// The next notice after those that the display is starting.
fn next(told: &mpsc::Receiver<Notice>) -> Notice {
    loop {
        let notice = told.recv_timeout(Duration::from_secs(10)).unwrap();
        if notice != Notice::Closed(Closed::Starting) {
            return notice;
        }
    }
}

#[test]
fn started_app_opens_the_display_and_cleans_on_time_by_itself() {
    let (dir, book, hand) = (TempDir::new("app"), book("book"), Hand::at(T));
    let bundled = policy(T, &[(&book, T + 200)]);
    let (_app, told) = started(&dir, &hand, bundled, book);
    assert_eq!(next(&told), Notice::Open);
    hand.set(T + 200);
    assert_eq!(next(&told), Notice::Changed);
}

#[test]
fn started_app_goes_on_with_the_schedule_while_the_display_is_closed() {
    let (dir, book, hand) = (TempDir::new("app-closed"), book("book"), Hand::at(T));
    let bundled = policy(T + 1 + EPS, &[(&book, FOREVER)]);
    let (_app, told) = started(&dir, &hand, bundled, book);
    assert_eq!(next(&told), CLOSED);
    hand.set(T + 1);
    assert_eq!(next(&told), Notice::Open);
}

#[test]
fn started_app_without_its_database_says_why() {
    let (dir, book) = (TempDir::new("app-busy"), book("book"));
    let _other = Store::open(&dir.db()).unwrap();
    let (_app, told) = started(&dir, &Hand::at(T), policy(T, &[]), book);
    assert_eq!(next(&told), Notice::Closed(Closed::Busy));
}

#[test]
fn commands_have_the_database_while_the_schedule_waits() {
    let (dir, book, hand) = (TempDir::new("app-commands"), book("book"), Hand::at(T));
    let mut bundled = desk::policy(T, &[&book], &desk::CITE);
    for rule in &mut bundled.rules {
        rule.until = Time(T + DAY);
    }
    let rev = book.rev();
    let (app, told) = started(&dir, &hand, bundled, book);
    assert_eq!(next(&told), Notice::Open);
    let (tell, answered) = mpsc::channel();
    std::thread::spawn(move || {
        app.search("oo", None, |answer| tell.send(answer).unwrap());
        app.page(rev, PageIdx(0), 10, |answer| tell.send(answer).unwrap());
        let (aoff, len) = (0, 1);
        let place = Passage { rev, aoff, len };
        app.quote(place, true, |answer| tell.send(answer).unwrap());
        app.share(place, true, |answer| tell.send(answer).unwrap());
        app.replace_key(|answer| tell.send(answer).unwrap());
    });
    let answer = |_| answered.recv_timeout(Duration::from_secs(10)).unwrap();
    let answers: Vec<_> = (0..6).map(answer).collect();
    let until = Some(Time(T + DAY));
    assert!(
        matches!(
            &answers[..],
            [
                Answer::Fragments { until: a, .. },
                Answer::SearchEnd { revisions: 1 },
                Answer::Page { until: b, .. },
                Answer::Quote { until: c, .. },
                Answer::Shared(_),
                Answer::Done,
            ] if [a, b, c] == [&until; 3]
        ),
        "{answers:?}"
    );
}

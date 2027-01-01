// SPDX-License-Identifier: MPL-2.0
//! The start and the schedule (docs/specs/quote-path.md «Запуск», docs/specs/book-package.md
//! «Обязательства вызывающей стороны», 1 and 2), and how the commands share the database with
//! the schedule.

use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::thread;
use std::time::Duration;

use idris_codec::write_policy;
use idris_core::{PageIdx, RevId, Time};
use idris_evidence_core::Policy;
use idris_package::Package;
use idris_pdf::{PdfError, Raster};
use idris_signer::KeyStore;
use idris_storage::{Display, Displayed, Error, Passage, Store, Transition};

use crate::view::{Closed, Notice, View};
use crate::{Answer, Next, Unavailable};

// Ticks are milliseconds.
const MINUTE: u64 = 60 * 1000;
const DAY: u64 = 24 * 60 * MINUTE;
/// ε of P1, not justified (docs/specs/security.md, question 3).
const EPS: u64 = DAY;

/// The clock of the device, in milliseconds since 1970.
pub type Clock = Box<dyn Fn() -> Time + Send + Sync>;

/// The pdf process: draws the page of a PDF with this number, counted from 1, in at most so many
/// pixels of width.
pub type Render = Box<dyn Fn(&[u8], u32, u32) -> Result<Raster, PdfError> + Send + Sync>;

/// The key store of the OS. One per process: see `SecretServiceKeys` of `idris-signer`.
pub type Keys = Box<dyn KeyStore + Send + Sync>;

/// What the app brings along.
pub struct Bundle {
    pub policy: Policy,
    pub package: Package,
}

/// The core of the running app. One per process: it has the database open.
pub struct App {
    core: Arc<Core>,
}

impl App {
    /// Start the core with the database at `path`. The display is closed until the thread of the
    /// schedule has opened the database and gone through the steps of the start;
    /// [`App::watch`] tells when. Fails only if that thread cannot be made.
    pub fn start(
        path: PathBuf,
        clock: Clock,
        render: Render,
        keys: Keys,
        bundle: Bundle,
    ) -> std::io::Result<App> {
        let core = Arc::new(Core::new(clock, render, keys, bundle));
        let schedule = core.clone();
        thread::Builder::new()
            .name("idris-schedule".to_owned())
            .spawn(move || schedule.run(&path))?;
        Ok(App { core })
    }

    /// Tell `watcher` at once whether the display is open, and then every change of it. There
    /// is one watcher, as the app has one window: a new one replaces the former.
    ///
    /// The display waits while `watcher` runs, so it has to return soon and not to call the
    /// core.
    pub fn watch(&self, watcher: impl FnMut(Notice) + Send + 'static) {
        lock(&self.core.view).watch(Box::new(watcher));
    }

    /// Look for `query` in every stored text, or go on in one of them from `next`. Each text
    /// has an answer of its own, by the order of their addresses: at most 50 fragments, as
    /// [`idris_search::search`] orders them, or why there are none. The last answer is
    /// [`Answer::SearchEnd`]. A search that does not begin has but one answer,
    /// [`Answer::Unavailable`]: the display is closed, the query is refused or the list of the
    /// texts is not read, in this order.
    ///
    /// This and the other commands answer into `send`. The database waits while it runs, so it
    /// has to return soon and not to call the core.
    pub fn search(&self, query: &str, next: Option<Next>, send: impl FnMut(Answer)) {
        self.core.search(query, next, send);
    }

    /// Draw the page `page` of the PDF of `rev`, `width` pixels wide at most. There is one
    /// answer: [`Answer::Page`], or the first reason why not. The display is closed, the text is
    /// not stored, the clock is behind, no Anchor in force names the page: these are found
    /// before it is drawn, and again after that, the clock then first, before Cur decides.
    pub fn page(&self, rev: RevId, page: PageIdx, width: u32, send: impl FnMut(Answer)) {
        self.core.page(rev, page, width, send);
    }

    /// Quote `place` with its page, or without it if `fb` allows that and the page is not
    /// confirmed. There is one answer: [`Answer::Quote`], [`Answer::Withheld`] with the reason
    /// of the gate, or why there is neither.
    ///
    /// The unit that is saved for the place is shown after V4. If there is none, Cur has changed
    /// or the term of the quote has ended, the gate answers anew, and its answer is signed: twice
    /// in one command at most. If the cleanup or a new key deletes the request meanwhile, the
    /// command begins anew, once at most. After that the answer is [`Unavailable::Failed`], as
    /// for a damaged unit, which is neither shown nor replaced. To sign, the user may have to
    /// open the key store.
    pub fn quote(&self, place: Passage, fb: bool, send: impl FnMut(Answer)) {
        self.core.quote(place, fb, send);
    }

    /// Give the quote of `place` as text to send: its text, an empty line, the source and, on a
    /// line of its own, `ص` with the printed numbers of its pages, if the gate has confirmed them
    /// and they have any. Nothing in it tells that the quote was checked.
    ///
    /// This is [`App::quote`] once more, with its conditions at this moment, and not a copy of
    /// what is on the screen. There is one answer: [`Answer::Shared`], or that of a quote that is
    /// refused.
    pub fn share(&self, place: Passage, fb: bool, send: impl FnMut(Answer)) {
        self.core.share(place, fb, send);
    }

    /// Replace the release key, if its seed is lost. There is one answer: [`Answer::Done`],
    /// also if there was nothing to replace, or why not: the display is closed, the key store
    /// does not answer, the clock is behind. With the key the saved quotes go; each is made
    /// again when it is asked for. The user may have to open the key store meanwhile.
    pub fn replace_key(&self, send: impl FnMut(Answer)) {
        self.core.replace_key(send);
    }
}

pub(crate) struct Core {
    pub(crate) clock: Clock,
    pub(crate) render: Render,
    pub(crate) keys: Keys,
    bundle: Bundle,
    /// Locked alone or after `store`, never before it.
    pub(crate) view: Mutex<View>,
    /// The database, once it is open.
    pub(crate) store: OnceLock<Mutex<Store>>,
}

/// What a pass has found out besides the state of the display.
#[derive(Default)]
struct Found {
    /// Whether a text or units were deleted.
    deleted: bool,
    /// The moment of the next cleanup.
    cleanup: Option<Time>,
    /// The moment at which a step that has failed may go through.
    retry: Option<Time>,
}

impl Core {
    pub(crate) fn new(clock: Clock, render: Render, keys: Keys, bundle: Bundle) -> Core {
        Core {
            clock,
            render,
            keys,
            bundle,
            view: Mutex::new(View::new()),
            store: OnceLock::new(),
        }
    }

    /// The thread of the schedule. It ends when no change ahead is known.
    pub(crate) fn run(&self, path: &Path) {
        let Some(store) = self.open(path) else {
            return;
        };
        let store = self.store.get_or_init(|| Mutex::new(store));
        loop {
            // The whole pass has the database, so a display that has begun sees the state
            // before it or after it. The commands have the database while the schedule waits.
            let next = self.pass(&mut lock(store));
            let Some(wake) = next else {
                return;
            };
            self.wait(wake);
        }
    }

    /// Why no command may give content, if the display is closed.
    pub(crate) fn opened(&self) -> Result<(), Unavailable> {
        let closed = lock(&self.view).closed();
        closed.map_or(Ok(()), |why| Err(Unavailable::Closed(why)))
    }

    /// The database, which is there whenever the display has ever been open.
    pub(crate) fn store(&self) -> Result<MutexGuard<'_, Store>, Unavailable> {
        self.database().map(lock)
    }

    /// The same for the signer, which does not hold it while the key store waits for the user.
    pub(crate) fn database(&self) -> Result<&Mutex<Store>, Unavailable> {
        self.store.get().ok_or(Unavailable::Failed)
    }

    /// [`Store::show`] for a command: first the display must still be open. The error is why
    /// nothing was sent.
    pub(crate) fn display<T, E: From<Error> + From<Unavailable>>(
        &self,
        read: impl FnOnce(&Transition<'_>) -> Result<Display<T>, E>,
        send: impl FnOnce(T, Option<Time>),
    ) -> Result<(), E> {
        let read = |tr: &Transition<'_>| {
            self.opened()?;
            read(tr)
        };
        match self.store()?.show(&self.clock, read, send)? {
            Displayed::Sent => Ok(()),
            Displayed::Refused(outcome) => Err(Unavailable::from(outcome).into()),
        }
    }

    /// The database, or the display is closed for good.
    pub(crate) fn open(&self, path: &Path) -> Option<Store> {
        let closed = match Store::open(path) {
            Ok(store) => return Some(store),
            Err(Error::Busy) => Closed::Busy,
            Err(_) => Closed::Database,
        };
        lock(&self.view).set(Some(closed), false);
        None
    }

    /// One pass over the steps of the start. It opens the display or closes it, and gives the
    /// moment of the next pass, `None` if nothing can change any more.
    ///
    /// The schedule repeats all of the steps and not only the cleanup: a step that was done
    /// before does nothing, except that an import that Cur does not allow is decided, and
    /// recorded, again.
    pub(crate) fn pass(&self, store: &mut Store) -> Option<Time> {
        let mut found = Found::default();
        let closed = self.steps(store, &mut found).err();
        if closed == Some(Closed::Clock) {
            found.retry = Some(self.after(MINUTE));
        }
        lock(&self.view).set(closed, found.deleted);
        found.cleanup.into_iter().chain(found.retry).min()
    }

    /// The steps in their order, or why the display has to be closed.
    fn steps(&self, store: &mut Store, found: &mut Found) -> Result<(), Closed> {
        let published = self.publish(store);
        match published {
            Err(Error::ClockBehindWatermark) => return Err(Closed::Clock),
            Err(Error::PolicyFromFuture) => {
                let iss = self.bundle.policy.iss;
                found.retry = Some(Time(iss.0.saturating_sub(EPS)));
            }
            _ => {}
        }
        self.cleanup(store, found)?;
        // The app knows of a newer policy than Cur (threat У22 of docs/specs/security.md).
        if published.is_err() {
            return Err(Closed::Unchecked);
        }
        self.import(store, found)?;
        self.cleanup(store, found)
    }

    /// Publish the policy of the app, if it is newer than Cur.
    fn publish(&self, store: &mut Store) -> Result<(), Error> {
        let policy = &self.bundle.policy;
        let cur = store.current_policy()?;
        if cur.is_some_and(|cur| policy.iss <= cur.iss) {
            return Ok(());
        }
        let mut transition = store.begin(&self.clock)?;
        transition.publish_policy(&write_policy(policy), EPS)?;
        transition.commit()
    }

    fn cleanup(&self, store: &mut Store, found: &mut Found) -> Result<(), Closed> {
        let cleaned = store
            .context()
            .and_then(|ctx| store.cleanup(&self.clock, &ctx));
        match cleaned {
            Ok(cleaned) => {
                found.deleted |= cleaned.deleted;
                found.cleanup = cleaned.next;
                Ok(())
            }
            Err(Error::ClockBehindWatermark) => Err(Closed::Clock),
            Err(_) => {
                found.cleanup = Some(self.after(DAY));
                Err(Closed::Unchecked)
            }
        }
    }

    /// Import the package of the app. Without it the texts that are stored stay, so only the
    /// clock closes the display.
    fn import(&self, store: &mut Store, found: &mut Found) -> Result<(), Closed> {
        let mut t = Time(0);
        let clock = || {
            t = (self.clock)();
            t
        };
        let imported = store
            .context()
            .and_then(|ctx| store.import_package(clock, &ctx, &self.bundle.package));
        match imported {
            Err(Error::ClockBehindWatermark) => return Err(Closed::Clock),
            Err(Error::NotFresh) => {
                let cur = store.current_policy().ok().flatten();
                // Otherwise Cur has ended, and time does not help. A mutant with `>=` survives:
                // at its iss a policy is in force, for WF_Π demands Δ > 0.
                found.retry = cur.map(|cur| cur.iss).filter(|iss| *iss > t);
            }
            _ => {}
        }
        Ok(())
    }

    /// The moment `ticks` from now.
    fn after(&self, ticks: u64) -> Time {
        Time((self.clock)().0.saturating_add(ticks))
    }

    pub(crate) fn wait(&self, wake: Time) {
        loop {
            let now = (self.clock)();
            if now >= wake {
                return;
            }
            thread::sleep(pause(now, wake));
        }
    }
}

/// How long to sleep before the clock is looked at again: until `wake`, but a minute at most.
/// The clock may be set meanwhile, and a sleep does not count the time in which the device
/// was suspended.
pub(crate) fn pause(now: Time, wake: Time) -> Duration {
    Duration::from_millis(wake.0.saturating_sub(now.0).min(MINUTE))
}

/// A thread that panicked has left whole what it had locked: the state of the display is set in
/// one step, and a transition of the database that was not committed is rolled back.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

// SPDX-License-Identifier: MPL-2.0
//! The start and the schedule (docs/specs/quote-path.md «Запуск», docs/specs/book-package.md
//! «Обязательства вызывающей стороны», 1 and 2).

use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::Duration;

use idris_codec::write_policy;
use idris_core::Time;
use idris_evidence_core::Policy;
use idris_package::Package;
use idris_storage::{Error, Store};

use crate::view::{Closed, Notice, View};

// Ticks are milliseconds.
const MINUTE: u64 = 60 * 1000;
const DAY: u64 = 24 * 60 * MINUTE;
/// ε of P1, not justified (docs/specs/security.md, question 3).
const EPS: u64 = DAY;

/// The clock of the device, in milliseconds since 1970.
pub type Clock = Box<dyn Fn() -> Time + Send + Sync>;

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
    pub fn start(path: PathBuf, clock: Clock, bundle: Bundle) -> std::io::Result<App> {
        let core = Arc::new(Core::new(clock, bundle));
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
}

pub(crate) struct Core {
    clock: Clock,
    bundle: Bundle,
    pub(crate) view: Mutex<View>,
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
    pub(crate) fn new(clock: Clock, bundle: Bundle) -> Core {
        Core {
            clock,
            bundle,
            view: Mutex::new(View::new()),
        }
    }

    /// The thread of the schedule. It ends when no change ahead is known.
    fn run(&self, path: &Path) {
        let Some(mut store) = self.open(path) else {
            return;
        };
        while let Some(wake) = self.pass(&mut store) {
            self.wait(wake);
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

/// A thread that panicked with the state of the display has left it whole.
fn lock(view: &Mutex<View>) -> MutexGuard<'_, View> {
    view.lock().unwrap_or_else(PoisonError::into_inner)
}

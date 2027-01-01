// SPDX-License-Identifier: MPL-2.0
//! A device for the tests: the database in a folder of its own, and a key store in memory.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Mutex, MutexGuard, TryLockError};

use idris_codec::{write_anchor, write_entry, write_policy, write_skeleton};
use idris_core::*;
use idris_evidence_core::*;
use idris_storage::{AuditEvent, Passage, Release, Requested, Store};

use super::{RUSSIAN, digest, policy, seed, word};
use crate::{KeyStore, Prepared, Refusal, Seed, Signed, Unavailable};

/// What the key store does wrong.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Fault {
    None,
    /// It is closed.
    Closed,
    /// It is closed at the next call, and then open.
    ClosedOnce,
    /// It answers `put` and `get`, but not `delete`.
    KeepsAll,
    /// It takes a seed and is closed after that.
    ClosesAfterPut,
    /// It takes a seed and does not keep it.
    Forgets,
    /// It keeps another seed than the one it was given.
    Changes,
}

type Act = Box<dyn FnOnce(&Device)>;

fn blob(b: &[u8]) -> String {
    let hex: String = b.iter().map(|b| format!("{b:02x}")).collect();
    format!("x'{hex}'")
}

pub(super) struct Device {
    pub(super) dir: PathBuf,
    pub(super) store: Mutex<Store>,
    /// The Entry of the place that the user asks for.
    pub(super) entry: Entry,
    pub(super) seeds: RefCell<BTreeMap<Digest, [u8; 32]>>,
    pub(super) fault: Cell<Fault>,
    /// What another thread does while the key store takes the next seed.
    pub(super) meanwhile: RefCell<Option<Act>>,
    /// What another thread does before the key store looks for the next seed.
    pub(super) before_get: RefCell<Option<Act>>,
    /// How long each call of the key store waits for the user.
    pub(super) wait: Cell<u64>,
    /// How long it has waited since the clock was set.
    pub(super) waited: Cell<u64>,
}

impl Device {
    /// A device without a policy, a key and a request. Its store has the word of the examples.
    pub(super) fn empty() -> Device {
        Device::with_schema("")
    }

    /// The same, where `sql` has been run in the database.
    pub(super) fn with_schema(sql: &str) -> Device {
        Device::with_records(&[word()], &[], sql)
    }

    /// The same with these records, put there past the import and the acquisition. The user
    /// asks for the place of the first entry.
    fn with_records(entries: &[Entry], anchors: &[Anchor], sql: &str) -> Device {
        static N: AtomicU32 = AtomicU32::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("idris-signer-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db = dir.join("core.sqlite");
        drop(Store::open(&db).unwrap());
        let conn = rusqlite::Connection::open(&db).unwrap();
        let prepare = "PRAGMA foreign_keys = OFF; DROP TRIGGER entry_allowed;";
        let entries_sql: String = entries.iter().map(insert_entry).collect();
        let anchors_sql: String = anchors.iter().map(insert_anchor).collect();
        for sql in [prepare, &entries_sql, &anchors_sql, sql] {
            conn.execute_batch(sql).unwrap();
        }
        drop(conn);
        Device {
            store: Mutex::new(Store::open(&db).unwrap()),
            entry: entries[0].clone(),
            dir,
            seeds: RefCell::default(),
            fault: Cell::new(Fault::None),
            meanwhile: RefCell::default(),
            before_get: RefCell::default(),
            wait: Cell::default(),
            waited: Cell::default(),
        }
    }

    /// A device that is ready to answer about the first of `entries`.
    pub(super) fn ready_with(entries: &[Entry], anchors: &[Anchor]) -> Device {
        let device = Device::with_records(entries, anchors, "");
        device.get_ready();
        device
    }

    /// A device whose COMMIT fails after a row was added to `table`, if `when` holds of it.
    pub(super) fn with_failing_commit(table: &str, when: &str) -> Device {
        Device::with_schema(&format!(
            "CREATE TABLE parent (id INTEGER PRIMARY KEY) STRICT;
             CREATE TABLE child (
                 id INTEGER REFERENCES parent (id) DEFERRABLE INITIALLY DEFERRED
             ) STRICT;
             CREATE TRIGGER no_commit AFTER INSERT ON {table} WHEN {when}
             BEGIN INSERT INTO child (id) VALUES (1); END;"
        ))
    }

    /// The policy of the examples, the key 0 and the request 7 are accepted at 500.
    pub(super) fn ready() -> Device {
        let device = Device::empty();
        device.get_ready();
        device
    }

    pub(super) fn get_ready(&self) {
        self.publish(500, &policy(5000));
        self.add_key(500, 0);
        assert_eq!(self.ask(500, 7, true), digest(7));
    }

    /// The user asks for the place, without its page too if `fb`. The number of the stored
    /// request: `n`, if it is new.
    pub(super) fn ask(&self, t: u64, n: u8, fb: bool) -> Digest {
        self.ask_in(RUSSIAN, t, n, fb)
    }

    /// The same where the language of the interface is `loc`.
    pub(super) fn ask_in(&self, loc: Lang, t: u64, n: u8, fb: bool) -> Digest {
        let place = Passage {
            rev: self.entry.rev,
            aoff: self.entry.base,
            len: self.entry.txt.len() as u64,
        };
        let mut store = self.store();
        let answer = store.request(|| Time(t), &place, fb, loc, digest(n));
        match answer.unwrap() {
            Requested::Stored { rqid, ev, .. } if ev == self.entry.id => rqid,
            other => panic!("{other:?}"),
        }
    }

    /// The skeleton of the request with `fb`: the whole place and its page.
    pub(super) fn skeleton(&self, fb: bool) -> Vec<u8> {
        let quote = SkeletonItem::Quote(QuoteItem {
            pid: PropId(0),
            ev: self.entry.id,
            off: 0,
            len: self.entry.txt.len() as u64,
            preq: Some(PageRequest {
                fac: FacId(self.entry.obj.0),
                fallback: fb,
            }),
        });
        let (uid, items) = (UnitId(0), vec![quote]);
        write_skeleton(&Skeleton { uid, items }).unwrap()
    }

    pub(super) fn store(&self) -> MutexGuard<'_, Store> {
        self.store.lock().unwrap()
    }

    /// Accept the policy at the moment `t`; its `pid` is the address of its bytes.
    pub(super) fn publish(&self, t: u64, policy: &Policy) -> PolicyId {
        let object = write_policy(policy);
        let mut store = self.store();
        let mut transition = store.begin(|| Time(t)).unwrap();
        transition.publish_policy(&object, 0).unwrap();
        transition.commit().unwrap();
        PolicyId(object.address)
    }

    /// Make the key `key` of the vectors the current one, with its seed in the key store.
    pub(super) fn add_key(&self, t: u64, key: usize) -> Digest {
        let seed = seed(key);
        let key_id = self.add_public_key(t, &seed.public());
        self.seeds.borrow_mut().insert(key_id, *seed.as_bytes());
        key_id
    }

    pub(super) fn add_public_key(&self, t: u64, public: &[u8; 32]) -> Digest {
        let mut store = self.store();
        let mut transition = store.begin(|| Time(t)).unwrap();
        let key_id = transition.add_release_key(public).unwrap();
        transition.commit().unwrap();
        key_id
    }

    /// The key_id of the current key.
    pub(super) fn key(&self) -> Option<Digest> {
        let key = self.store().current_release_key().unwrap();
        key.map(|key| key.key_id)
    }

    /// The key_id of every seed in the key store.
    pub(super) fn kept(&self) -> Vec<Digest> {
        self.seeds.borrow().keys().copied().collect()
    }

    pub(super) fn watermark(&self) -> Option<Time> {
        self.store().watermark().unwrap()
    }

    /// The releases in AuditLog and their moments.
    pub(super) fn releases(&self) -> Vec<(Time, Release)> {
        let records = self.store().audit_records().unwrap();
        let releases = records.into_iter().filter_map(|record| match record.event {
            AuditEvent::Release(release) => Some((record.t, release)),
            _ => None,
        });
        releases.collect()
    }

    /// A clock that shows `t` now. It is read only with the database in hand: a moment that was
    /// read before a wait is already past.
    fn clock(&self, t: u64) -> impl Fn() -> Time {
        self.waited.set(0);
        move || {
            let held = matches!(self.store.try_lock(), Err(TryLockError::WouldBlock));
            assert!(held, "the clock is read before the wait for the database");
            Time(t + self.waited.get())
        }
    }

    /// The unit for the request 7, computed at the moment `t`.
    pub(super) fn prepare(&self, t: u64) -> Result<Prepared, Refusal> {
        self.prepare_skeleton(t, &self.skeleton(true))
    }

    pub(super) fn prepare_skeleton(&self, t: u64, skeleton: &[u8]) -> Result<Prepared, Refusal> {
        self.prepare_request(t, digest(7), skeleton)
    }

    pub(super) fn prepare_request(
        &self,
        t: u64,
        rqid: Digest,
        skeleton: &[u8],
    ) -> Result<Prepared, Refusal> {
        crate::prepare(&self.store, self.clock(t), rqid, skeleton)
    }

    pub(super) fn sign(&self, t: u64, prepared: Prepared) -> Result<Signed, Refusal> {
        crate::sign(&self.store, self, self.clock(t), prepared)
    }

    pub(super) fn ensure_key(&self, t: u64) -> Result<(), Refusal> {
        crate::ensure_key(&self.store, self, self.clock(t))
    }

    pub(super) fn replace_key(&self, t: u64) -> Result<(), Refusal> {
        crate::replace_key(&self.store, self, self.clock(t))
    }

    /// The seeds are lost, and the user has the key replaced.
    pub(super) fn replace_lost_key(&self, t: u64) {
        self.seeds.borrow_mut().clear();
        self.replace_key(t).unwrap();
    }
}

fn insert_entry(e: &Entry) -> String {
    let object = write_entry(e);
    let [ev, rev] = [object.address, e.rev.0].map(|d| blob(&d.0));
    let (aoff, len, body) = (e.base, e.txt.len(), blob(&object.bytes));
    format!(
        "INSERT INTO entry (ev, rev, aoff, len, body) VALUES ({ev}, {rev}, {aoff}, {len}, {body});"
    )
}

fn insert_anchor(a: &Anchor) -> String {
    let object = write_anchor(a);
    let [aid, rev, fac] = [object.address, a.rev.0, a.fac.0].map(|d| blob(&d.0));
    let body = blob(&object.bytes);
    format!("INSERT INTO anchor (aid, rev, fac, st, body) VALUES ({aid}, {rev}, {fac}, 0, {body});")
}

impl Device {
    /// Every call of the key store begins here: a key store that waits for the user must
    /// not keep the database from the other threads.
    fn answers(&self) -> Result<(), Unavailable> {
        let free = !matches!(self.store.try_lock(), Err(TryLockError::WouldBlock));
        assert!(free, "the database waits for the key store");
        self.waited.set(self.waited.get() + self.wait.get());
        match self.fault.get() {
            Fault::Closed => Err(Unavailable),
            Fault::ClosedOnce => {
                self.fault.set(Fault::None);
                Err(Unavailable)
            }
            _ => Ok(()),
        }
    }
}

impl KeyStore for Device {
    fn put(&self, key_id: &Digest, seed: &Seed) -> Result<(), Unavailable> {
        self.answers()?;
        let mut kept = *seed.as_bytes();
        if self.fault.get() == Fault::Changes {
            kept[0] ^= 1;
        }
        if self.fault.get() != Fault::Forgets {
            self.seeds.borrow_mut().insert(*key_id, kept);
        }
        if self.fault.get() == Fault::ClosesAfterPut {
            self.fault.set(Fault::Closed);
        }
        let act = self.meanwhile.take();
        if let Some(act) = act {
            act(self);
        }
        Ok(())
    }

    fn get(&self, key_id: &Digest) -> Result<Option<Seed>, Unavailable> {
        self.answers()?;
        let act = self.before_get.take();
        if let Some(act) = act {
            act(self);
        }
        let seeds = self.seeds.borrow();
        Ok(seeds.get(key_id).and_then(|seed| Seed::from_slice(seed)))
    }

    fn delete(&self, key_id: &Digest) -> Result<(), Unavailable> {
        self.answers()?;
        if self.fault.get() == Fault::KeepsAll {
            return Err(Unavailable);
        }
        self.seeds.borrow_mut().remove(key_id);
        Ok(())
    }
}

impl Drop for Device {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

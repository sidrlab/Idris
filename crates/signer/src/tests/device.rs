// SPDX-License-Identifier: MPL-2.0
//! A device for the tests: the database in a folder of its own, and a key store in memory.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Mutex, MutexGuard, TryLockError};

use idris_codec::{write_anchor, write_policy};
use idris_core::*;
use idris_evidence_core::*;
use idris_storage::{AuditEvent, Release, Store};

use super::{digest, policy, seed, skeleton, word};
use crate::{KeyStore, Prepared, Refusal, Request, Seed, Signed, Unavailable};

/// What the key store does wrong.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Fault {
    None,
    /// It is closed.
    Closed,
    /// It answers `put` and `get`, but not `delete`.
    KeepsAll,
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
    pub(super) seeds: RefCell<BTreeMap<Digest, [u8; 32]>>,
    pub(super) fault: Cell<Fault>,
    /// What another thread does while the key store takes the next seed.
    pub(super) meanwhile: RefCell<Option<Act>>,
    /// How long each call of the key store waits for the user.
    pub(super) wait: Cell<u64>,
    /// How long it has waited since the clock was set.
    waited: Cell<u64>,
}

impl Device {
    /// A device without a policy and without a key.
    pub(super) fn empty() -> Device {
        Device::with_schema("")
    }

    /// The same, where `sql` has been run in the database.
    pub(super) fn with_schema(sql: &str) -> Device {
        static N: AtomicU32 = AtomicU32::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("idris-signer-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db = dir.join("core.sqlite");
        drop(Store::open(&db).unwrap());
        let conn = rusqlite::Connection::open(&db).unwrap();
        conn.execute_batch(sql).unwrap();
        drop(conn);
        Device {
            store: Mutex::new(Store::open(&db).unwrap()),
            dir,
            seeds: RefCell::default(),
            fault: Cell::new(Fault::None),
            meanwhile: RefCell::default(),
            wait: Cell::default(),
            waited: Cell::default(),
        }
    }

    /// A device whose store has `anchors`, with the policy of the examples and the key 0.
    pub(super) fn with_anchors(anchors: &[Anchor]) -> Device {
        let insert = |a: &Anchor| {
            let object = write_anchor(a);
            let [aid, rev, fac] = [object.address, a.rev.0, a.fac.0].map(|d| blob(&d.0));
            let body = blob(&object.bytes);
            format!(
                "INSERT INTO anchor (aid, rev, fac, st, body) VALUES ({aid}, {rev}, {fac}, 0, {body});"
            )
        };
        let device = Device::with_schema(&anchors.iter().map(insert).collect::<String>());
        device.accept_policy_and_key();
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

    /// The policy of the examples and the key 0 are accepted at 500.
    pub(super) fn ready() -> Device {
        let device = Device::empty();
        device.accept_policy_and_key();
        device
    }

    pub(super) fn accept_policy_and_key(&self) {
        self.publish(500, &policy(5000));
        self.add_key(500, 0);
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

    /// The unit for the word of the examples, computed at the moment `t`.
    pub(super) fn prepare(&self, t: u64) -> Result<Prepared, Refusal> {
        self.prepare_skeleton(t, &skeleton(vec![]))
    }

    pub(super) fn prepare_skeleton(&self, t: u64, skeleton: &[u8]) -> Result<Prepared, Refusal> {
        let entries = [word()];
        self.prepare_request(t, &request(7, skeleton, &entries))
    }

    pub(super) fn prepare_request(&self, t: u64, rq: &Request<'_>) -> Result<Prepared, Refusal> {
        crate::prepare(&self.store, self, self.clock(t), rq)
    }

    pub(super) fn sign(&self, t: u64, prepared: Prepared) -> Result<Signed, Refusal> {
        crate::sign(&self.store, self, self.clock(t), prepared)
    }

    pub(super) fn replace_key(&self, t: u64) -> Result<(), Refusal> {
        crate::replace_key(&self.store, self, self.clock(t))
    }
}

/// The user selected the word of the examples and asked for no page.
pub(super) fn request<'a>(rqid: u8, skeleton: &'a [u8], entries: &'a [Entry]) -> Request<'a> {
    Request {
        rqid: digest(rqid),
        // rus
        loc: Lang(0x72_7573),
        rev: RevId(digest(2)),
        aoff: 0,
        len: 3,
        preq: None,
        skeleton,
        entries,
    }
}

impl Device {
    /// Every call of the key store begins here: a key store that waits for the user must
    /// not keep the database from the other threads.
    fn answers(&self) -> Result<(), Unavailable> {
        let free = !matches!(self.store.try_lock(), Err(TryLockError::WouldBlock));
        assert!(free, "the database waits for the key store");
        self.waited.set(self.waited.get() + self.wait.get());
        if self.fault.get() == Fault::Closed {
            return Err(Unavailable);
        }
        Ok(())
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
        let act = self.meanwhile.take();
        if let Some(act) = act {
            act(self);
        }
        Ok(())
    }

    fn get(&self, key_id: &Digest) -> Result<Option<Seed>, Unavailable> {
        self.answers()?;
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

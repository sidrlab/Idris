// SPDX-License-Identifier: MPL-2.0
// Integration test for idris-storage. The policy body is opaque to storage.
mod common;
use common::{TempDir, policy};
use idris_core::{Context, Digest, Op, PurpId, RevId, SubjId, TerrId, Time};
use idris_storage::{Decision, Error, Execution, Outcome, Shown, Store};

#[test]
fn offline_lease_boundary() {
    const H: u64 = 1 << 63;
    for (delta, until, expected) in [(H - 2, H, H - 1), (H - 1, H, H), (H - 1, 3, 3)] {
        let dir = TempDir::new("f005");
        let mut db = Store::open(&dir.db()).unwrap();
        let mut rev = policy(1, &[], &[]);
        rev.delta = delta;
        let mut tx = db.begin(|| Time(1)).unwrap();
        tx.publish_policy(&rev, 0).unwrap();
        tx.commit().unwrap();
        let cur = db.current_policy().unwrap().unwrap();
        assert_eq!((cur.iss, cur.delta), (Time(1), delta));
        assert_eq!(db.watermark().unwrap(), Some(Time(1)));

        let mut tx = db.begin(|| Time(2)).unwrap();
        // One matching active rule from 1, no revocations.
        let end = cur.iss.0.checked_add(cur.delta).unwrap();
        assert!(cur.iss <= tx.time() && tx.time().0 < end.min(until));
        let lease = end.min(until);
        assert_eq!(lease, expected);
        let d = Decision {
            op: Op::Offline,
            ctx: Context {
                subj: SubjId(1),
                ter: TerrId(0),
                pur: PurpId(1),
            },
            obj: RevId(Digest([7; 32])),
            ppid: rev.pid,
            outcome: Outcome::Allow,
            lease: Time(lease),
        };
        if expected == H {
            assert!(matches!(tx.decide(&d), Err(Error::OutOfRange)));
            assert!(matches!(tx.commit(), Err(Error::Poisoned)));
        } else {
            let decision = tx.decide(&d).unwrap();
            tx.execute(&Execution {
                decision,
                ctx: d.ctx,
                op: d.op,
                obj: d.obj,
                ppid: d.ppid,
                shown: Shown::Object,
            })
            .unwrap();
            tx.commit().unwrap();
        }
        drop(db);
        let db = Store::open(&dir.db()).unwrap();
        assert_eq!(db.current_policy().unwrap().unwrap().pid, rev.pid);
        assert_eq!(
            db.watermark().unwrap(),
            Some(Time(if expected == H { 1 } else { 2 }))
        );
    }
}

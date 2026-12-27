// SPDX-License-Identifier: MPL-2.0
//! Run as an integration test of the pinned idris-storage in a temporary copy.
//! The fixture supplies opaque bytes. These tests exercise the store, not WF_Π.
mod common;

use common::{TempDir, policy};
use idris_core::{Context, Digest, Op, PurpId, RevId, SubjId, TerrId, Time};
use idris_storage::{Decision, Error, Execution, Outcome, Shown, Store};

const HIGH: u64 = 1 << 63;

fn record(delta: u64, lease: u64, shown: Shown) -> Result<(), (&'static str, Error)> {
    let dir = TempDir::new("r3");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut rev = policy(1, &[], &[]);
    rev.delta = delta;
    let mut tx = store.begin(|| Time(1)).unwrap();
    tx.publish_policy(&rev, 0).unwrap();
    tx.commit().unwrap();
    assert_eq!(store.current_policy().unwrap().unwrap().delta, delta);

    let mut tx = store.begin(|| Time(1)).unwrap();
    let d = Decision {
        op: Op::Offline,
        ctx: Context {
            subj: SubjId(HIGH),
            ter: TerrId(0),
            pur: PurpId(1),
        },
        obj: RevId(Digest([7; 32])),
        ppid: rev.pid,
        outcome: Outcome::Allow,
        lease: Time(lease),
    };
    let decision = tx.decide(&d).map_err(|e| ("decide", e))?;
    tx.execute(&Execution {
        decision,
        ctx: d.ctx,
        op: d.op,
        obj: d.obj,
        ppid: d.ppid,
        shown,
    })
    .map_err(|e| ("execute", e))?;
    tx.commit().map_err(|e| ("commit", e))
}

#[test]
fn lease_can_exceed_sql_even_when_iss_and_delta_fit() {
    record(HIGH - 2, HIGH - 1, Shown::Object).unwrap();
    assert!(matches!(
        record(HIGH - 1, HIGH, Shown::Object),
        Err(("decide", Error::OutOfRange))
    ));
}

#[test]
fn page_and_offset_do_not_have_the_full_subject_width_in_the_log() {
    for shown in [
        Shown::Page(HIGH - 1),
        Shown::Range {
            off: HIGH - 1,
            len: 1,
        },
    ] {
        record(2, 3, shown).unwrap();
    }
    for shown in [Shown::Page(HIGH), Shown::Range { off: HIGH, len: 1 }] {
        assert!(matches!(
            record(2, 3, shown),
            Err(("execute", Error::OutOfRange))
        ));
    }
}

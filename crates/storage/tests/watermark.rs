// SPDX-License-Identifier: MPL-2.0
//! ADR-0015 «Линеаризация S11»: the first step of every transition is the
//! watermark; a moment before it is refused and nothing changes.

mod common;

use common::TempDir;
use idris_core::Time;
use idris_storage::{Error, Store};

#[test]
fn committed_transition_sets_the_watermark() {
    let dir = TempDir::new("wm-set");
    let mut store = Store::open(&dir.db()).unwrap();
    store.begin(|| Time(100)).unwrap().commit().unwrap();
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    store.begin(|| Time(100)).unwrap().commit().unwrap();
    store.begin(|| Time(250)).unwrap().commit().unwrap();
    assert_eq!(store.watermark().unwrap(), Some(Time(250)));
}

#[test]
fn moment_before_the_watermark_is_refused_also_after_restart() {
    let dir = TempDir::new("wm-behind");
    {
        let mut store = Store::open(&dir.db()).unwrap();
        store.begin(|| Time(500)).unwrap().commit().unwrap();
        assert!(matches!(
            store.begin(|| Time(499)),
            Err(Error::ClockBehindWatermark)
        ));
        assert_eq!(store.watermark().unwrap(), Some(Time(500)));
    }
    let mut store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.watermark().unwrap(), Some(Time(500)));
    assert!(matches!(
        store.begin(|| Time(0)),
        Err(Error::ClockBehindWatermark)
    ));
}

#[test]
fn dropped_transition_does_not_move_the_watermark() {
    let dir = TempDir::new("wm-drop");
    let mut store = Store::open(&dir.db()).unwrap();
    store.begin(|| Time(10)).unwrap().commit().unwrap();
    drop(store.begin(|| Time(20)).unwrap());
    assert_eq!(store.watermark().unwrap(), Some(Time(10)));
}

#[test]
fn moment_beyond_i64_is_refused() {
    let dir = TempDir::new("wm-range");
    let mut store = Store::open(&dir.db()).unwrap();
    assert!(matches!(
        store.begin(|| Time(1 << 63)),
        Err(Error::OutOfRange)
    ));
    assert_eq!(store.watermark().unwrap(), None);
}

// SPDX-License-Identifier: MPL-2.0
//! Tests of the parts that the crate does not export.

mod answer;
#[path = "../../storage/tests/common/mod.rs"]
mod common;
mod desk;
mod key;
mod page;
mod quote;
mod search;
mod start;
mod steps;
mod vault;
mod view;

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use idris_core::Time;

use crate::{Clock, Notice};

/// A clock that shows what it is set to.
#[derive(Clone)]
struct Hand(Arc<AtomicU64>);

impl Hand {
    fn at(t: u64) -> Hand {
        Hand(Arc::new(AtomicU64::new(t)))
    }

    fn set(&self, t: u64) {
        self.0.store(t, Ordering::SeqCst);
    }

    fn now(&self) -> Time {
        Time(self.0.load(Ordering::SeqCst))
    }

    fn clock(&self) -> Clock {
        self.clock_after(&[])
    }

    /// A clock that first shows the moments `first`, one at each reading, and then this hand.
    fn clock_after(&self, first: &[u64]) -> Clock {
        let first: Vec<_> = first.iter().rev().map(|t| Time(*t)).collect();
        let (hand, first) = (self.clone(), Mutex::new(first));
        Box::new(move || first.lock().unwrap().pop().unwrap_or_else(|| hand.now()))
    }
}

/// What a watcher was told.
#[derive(Clone, Default)]
struct Told(Arc<Mutex<Vec<Notice>>>);

impl Told {
    fn watcher(&self) -> Box<dyn FnMut(Notice) + Send> {
        let told = self.0.clone();
        Box::new(move |notice| told.lock().unwrap().push(notice))
    }

    /// What was told since the last call.
    fn take(&self) -> Vec<Notice> {
        std::mem::take(&mut self.0.lock().unwrap())
    }
}

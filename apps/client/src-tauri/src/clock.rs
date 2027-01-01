// SPDX-License-Identifier: MPL-2.0
//! The ticks of P1: milliseconds since 1970. build.rs has this file too.

use std::time::{SystemTime, UNIX_EPOCH};

use idris_core::Time;

/// The moment `now`. Before 1970 it is 0, and the core finds such a clock behind.
pub fn at(now: SystemTime) -> Time {
    let since = now.duration_since(UNIX_EPOCH).unwrap_or_default();
    Time(u64::try_from(since.as_millis()).unwrap_or(u64::MAX))
}

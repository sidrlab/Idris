// SPDX-License-Identifier: MPL-2.0
//! `Unicode18` against UAX #29. Expected answers come from the test file of
//! Unicode, from the rules as `uax29` writes them down a second time, or are
//! written out by hand; never from the function under test.

mod break_test;
mod definition;
mod edges;
mod examples;
mod runs;
mod uax29;

use idris_evidence_core::Graphemes;
use idris_graphemes::Unicode18;

fn boundary(win: &[char], sot: bool, eot: bool, j: usize) -> Option<bool> {
    Unicode18.boundary(win, sot, eot, j)
}

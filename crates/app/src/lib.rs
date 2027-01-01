// SPDX-License-Identifier: MPL-2.0
//! The path from a search to a quote and a page (contract docs/specs/quote-path.md): what the
//! client asks the core for, and when the core shows nothing. So far only the start, the
//! schedule of the cleanup and the state of the display.
//!
//! It knows nothing of Tauri: the client gives the file of the database, the clock and what
//! the app brings along.

// The lints of `idris-search`, except for the tests.
#![cfg_attr(
    not(test),
    forbid(
        clippy::indexing_slicing,
        clippy::string_slice,
        clippy::unwrap_used,
        clippy::expect_used,
        clippy::panic,
        clippy::unreachable,
        clippy::arithmetic_side_effects,
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        clippy::cast_sign_loss,
        clippy::must_use_candidate
    )
)]

mod start;
#[cfg(test)]
mod tests;
mod view;

pub use start::{App, Bundle, Clock};
pub use view::{Closed, Notice};

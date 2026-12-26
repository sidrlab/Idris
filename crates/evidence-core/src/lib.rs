// SPDX-License-Identifier: MPL-2.0
//! evidence-core: small deterministic functions of snapshot resolution, policy,
//! slice and admission; no network, LLM or search (ARCHITECTURE §3, contract
//! docs/specs/evidence-core.md). The check V4 of a signed package is in
//! `idris-verifier`, not here. Of the Idris crates it may depend only on
//! `idris-core` and `idris-verifier`, and on no external crate yet;
//! tools/check-workspace.py enforces this.
//!
//! Every function is pure and total: no input makes it panic.

#![forbid(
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
)]

mod manifest;
mod span;

pub use manifest::{Anchor, AnchorBasis, AnchorStatus, Entry, Manifest, lookup};
pub use span::{quote_end, slice};

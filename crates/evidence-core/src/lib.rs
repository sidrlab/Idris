// SPDX-License-Identifier: MPL-2.0
//! evidence-core: small deterministic functions of snapshot resolution, policy,
//! slice and admission; no network, LLM or search (ARCHITECTURE §3, contract
//! docs/specs/evidence-core.md). The check V4 of a signed package is in
//! `idris-verifier`, not here. Of the Idris crates it may depend only on
//! `idris-core`, and on no external crate yet. The product calls [`gate_a`] and
//! [`pep_answer`], never the module [`gate_parts`]. tools/check-workspace.py
//! enforces both.
//!
//! Every function is pure and total: no input makes it panic. For `gate_a` and
//! `admit_q` this holds when it holds for the [`Graphemes`] they are given and
//! the copies of the texts fit into memory.
//!
//! The comments cite A1-r5, the specification in research/evidence-agent, and
//! its model in Rocq, verification/evidence-agent/rocq. E0a is the part of A1-r5
//! without reviewed translations.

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

mod admit;
mod boundary;
mod gate;
mod manifest;
mod page;
mod policy;
mod snapshot;
mod span;

pub use admit::{PageRequest, PageState, QuoteItem, QuoteOut, QuoteRefusal, RequestContext};
pub use boundary::Graphemes;
pub use gate::{ReleaseItem, ReleaseUnit, Skeleton, SkeletonItem, UnitHeader, UnitRefusal, gate_a};
pub use manifest::{Anchor, AnchorBasis, AnchorStatus, Entry, Manifest};
pub use policy::{AuthEntry, Effect, Pat, PepAnswer, Policy, PolicyDecision, Rule, pep_answer};

/// The steps of [`gate_a`], public only for the tests of this crate. Each trusts
/// the checks before it: `admit_q` alone gives a quote under an expired policy.
pub mod gate_parts {
    pub use crate::admit::admit_q;
    pub use crate::manifest::lookup;
    pub use crate::span::{quote_end, slice};
}

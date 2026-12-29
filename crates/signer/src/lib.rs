// SPDX-License-Identifier: MPL-2.0
//! The release key and the signature of a ReleaseUnit (contract docs/specs/signer.md).
//!
//! Only an answer of the gate that this crate has computed itself can be signed: there is
//! no function that signs a unit or bytes given to it (threat У10 of
//! docs/specs/security.md).

// The lints of `idris-codec`. `expect` alone is allowed where a reason is written.
#![cfg_attr(
    not(test),
    forbid(
        clippy::indexing_slicing,
        clippy::string_slice,
        clippy::unwrap_used,
        clippy::panic,
        clippy::unreachable,
        clippy::arithmetic_side_effects,
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        clippy::cast_sign_loss,
        clippy::must_use_candidate
    ),
    deny(clippy::expect_used)
)]
#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "`prepare` and `sign`, which call it, come next (#76)"
    )
)]

mod assemble;
mod release;
mod seed;
#[cfg(test)]
mod tests;

pub use release::{Prepared, Request};

/// Why nothing was signed. This is no answer of the gate: there is no Reason, and AuditLog
/// has no record of it.
#[derive(Debug)]
pub enum Refusal {
    /// The skeleton asks for a translation, which this version does not have.
    Translation,
}

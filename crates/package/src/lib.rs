// SPDX-License-Identifier: MPL-2.0
//! The book package: reading and checking it, the addresses of what is in it, and the first
//! policy, made of its record of rights (contract docs/specs/book-package.md). A package is
//! a manifest in JSON and the two files that it names, one text revision and one facsimile.
//!
//! [`read_package`] is the boundary: a [`Package`] exists only when every check of
//! [`Refusal`] has passed, and nothing after it checks the package again.
//!
//! Every function is pure and answers any input without a panic, as long as the answer fits
//! into memory: there is no database, no clock and no file system here. The files come from
//! the caller. tools/check-workspace.py keeps the list of the dependencies.

// The same lints as in `idris-codec`.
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

mod form;
mod json;
mod package;
mod policy;

pub use package::{Package, Refusal, attribution, read_package};
pub use policy::{PolicyRefusal, first_policy};

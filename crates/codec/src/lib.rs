// SPDX-License-Identifier: MPL-2.0
//! The bytes of the scheme 1 and the addresses made of them (contract
//! docs/specs/codec.md): writing and strict reading of the types of A1-r5 that a
//! quote needs. The format is that of research/evidence-agent/CODEC.md, "CODEC"
//! below, with `n` = 1, `ℓ` = 32 and SHA-256.
//!
//! An object is `obj(m, v)` of CODEC: the length of the label `m`, the label, the
//! number of the scheme, the encoding of `v`. Its address is the SHA-256 of all
//! these bytes. Where a type has a field for its own address, the object is
//! without that field.
//!
//! Every function is pure and answers any input without a panic, as long as the
//! answer fits into memory. A function that reads accepts exactly the bytes that the
//! one that writes gives for some value (laws C1 and C2 of CODEC): nothing is
//! repaired, normalized or skipped, and the reason of a refusal is not told.
//! [`read_skeleton`] alone tells apart one more thing, a request for a translation,
//! which is never written. What a value means is not checked here: a
//! policy that G3 would refuse is read like any other.
//!
//! Once an object of the scheme 1 is stored or signed, no byte written here may
//! change, and nor may the limits of a skeleton: that would be a new scheme. The order
//! of the fields in a macro of `types` is such a thing too. A moment is in milliseconds
//! from 1970-01-01T00:00:00Z without leap seconds.
//!
//! A manifest, a unit, a signed unit and a request are only written. The core does not
//! read them back: a new issue assembles the manifest anew, and `idris-verifier` reads a
//! signed unit with code of its own.
//!
//! The crate depends on `idris-core`, `idris-evidence-core` and `sha2` alone;
//! tools/check-workspace.py enforces it.

// The same lints as in `idris-evidence-core`.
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

mod kinds;
mod object;
mod origin;
mod release;
mod skeleton;
mod types;

pub use object::{
    Object, content_address, object_address, read_anchor, read_entry, read_origin, read_policy,
    read_skeleton_object, release_key_id, skeleton_object, text_revision_address, write_anchor,
    write_entry, write_manifest, write_origin, write_policy, write_request, write_signed_unit,
    write_unit,
};
pub use origin::{Origin, OriginKind, OriginMethod};
pub use release::{Inputs, Meta, QuoteRequest, SignedUnit};
pub use skeleton::{N_MAX, SKELETON_BYTES_MAX, SkeletonRead, read_skeleton, write_skeleton};

/// The number of the scheme, `n` of CODEC: it stands in every object, and as
/// `schema` in the manifest.
pub const SCHEMA: u64 = 1;

/// The scalars whose UTF-8 is `b`, all of `b`; `None` if there are none such. U+FEFF
/// at the start is a scalar like any other. Nothing is normalized: é of one scalar and é
/// of two stay different texts.
#[must_use]
pub fn read_text(b: &[u8]) -> Option<Vec<char>> {
    Some(std::str::from_utf8(b).ok()?.chars().collect())
}

/// The UTF-8 of `x`, without a length before it.
#[must_use]
pub fn write_text(x: &[char]) -> Vec<u8> {
    x.iter().collect::<String>().into_bytes()
}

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

#[cfg(target_os = "android")]
mod android_keystore;
mod assemble;
mod key;
mod release;
#[cfg(target_os = "linux")]
mod secret_service;
mod seed;
#[cfg(test)]
mod tests;

use idris_storage::Error;

#[cfg(target_os = "android")]
pub use android_keystore::AndroidKeys;
pub use key::{KeyStore, Unavailable, ensure_key, replace_key};
pub use release::{Prepared, Signed, prepare, sign};
#[cfg(target_os = "linux")]
pub use secret_service::SecretServiceKeys;
pub use seed::Seed;

/// Why no signature was given. This is no answer of the gate: there is no Reason, and AuditLog
/// has no record of it, except perhaps after [`Refusal::Store`] of [`sign`]. The caller may
/// call [`prepare`] again once after [`Refusal::Changed`], and begin with [`ensure_key`] and a
/// new request once after [`Refusal::NoRequest`] or [`Refusal::KeyChanged`].
#[derive(Debug)]
pub enum Refusal {
    /// No policy was ever accepted.
    NoPolicy,
    /// The clock is behind the watermark, or behind the snapshot that the unit was computed
    /// from.
    Clock,
    /// There is no request of this number that a key could answer: the cleanup or a new key has
    /// deleted it, or there is no key yet.
    NoRequest,
    /// The skeleton asks for a translation, which this version does not have.
    Translation,
    /// Since the snapshot another policy was accepted, or the policy or a quote of a
    /// released unit has reached the end of its term.
    Changed,
    /// Since the snapshot the key was replaced.
    KeyChanged,
    /// The key store of the OS is closed or does not answer, or the user has refused to
    /// open it, or it does not give back the new seed that it has taken. The OS gives no
    /// random bytes for a new seed.
    KeyUnavailable,
    /// The key store is open, but the seed of the current key is not in it, cannot be
    /// decrypted, or gives another public key. Only [`replace_key`] on the command of the
    /// user helps.
    KeyLost,
    /// The database has failed, or a record in it cannot be read.
    Store(Error),
}

impl From<Error> for Refusal {
    fn from(e: Error) -> Refusal {
        match e {
            Error::ClockBehindWatermark => Refusal::Clock,
            other => Refusal::Store(other),
        }
    }
}

// SPDX-License-Identifier: Apache-2.0
//! The check V4 of a signed ReleaseUnit (contract docs/specs/signer.md, "V4"): its
//! signature, its form, and that it answers what is asked now. No text of a quote is to be
//! shown before [`verify`] has given it.
//!
//! It is usable by third parties too, including in the browser (ADR-0012): Apache-2.0
//! (DECISION §31, §39), and no other Idris crate among the dependencies, so taking it does
//! not bring MPL-2.0 code along. The bytes are read by code of its own, not by that of
//! `idris-codec`, which writes them. The format is that of
//! research/evidence-agent/CODEC.md, "CODEC" below, and of docs/specs/signer.md, in the
//! scheme 1.
//!
//! Every function is pure and answers any input without a panic. The memory it takes is
//! proportional to the length of the input.

// The same lints as in `idris-codec`; the tests inside the crate are free of them.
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

mod key;
mod read;
#[cfg(test)]
mod tests;
mod unit;

pub use key::ReleaseKey;
pub use unit::{Content, Item, Page, Quote, QuoteReason, Unit, UnitReason};

use read::SignedUnit;

/// The address of an object, or an identifier made of one.
pub type Digest = [u8; 32];

/// The number of the scheme, `n` of CODEC.
const SCHEMA: u64 = 1;
/// `ns`: the core on the device of the user (ADR-0013).
const DEVICE: u64 = 0;

/// For whom, where, for what and in what language: Context of A1-r5 Def. 6.1.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Context {
    pub subj: u64,
    pub ter: u64,
    pub pur: u64,
    pub loc: u64,
    /// The revision that the user selected.
    pub sel: Option<Digest>,
}

/// What the unit has to answer. The caller takes it from its own records and state, never
/// from the unit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Expected {
    /// `loc` and `sel` of the request as it was stored; the subject, the territory and the
    /// purpose as they are now.
    pub context: Context,
    pub rqid: Digest,
    /// The address of the request.
    pub dreq: Digest,
    /// The policy in force.
    pub ppid: Digest,
}

/// The first check of V4 that fails. The user is told of all of them alike; the kinds are
/// for the core and the tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// The bytes are not signed by the trusted key: changed, or signed by another one. The
    /// two cannot be told apart.
    Signature,
    /// The bytes are not a signed unit of the scheme 1 that the gate can give, or there is
    /// a translation in it.
    Format,
    /// The unit names another key than the one that signed it.
    Key,
    /// The unit is of another service, scheme or context.
    Context,
    /// The unit answers another request.
    Request,
    /// The unit was issued under another policy: the core issues it again.
    Policy,
    /// The clock is behind the moment of the issue.
    Time,
}

/// The unit whose object is `su`, as it may be shown at the moment `t`, or the first of
/// the checks 1-7 that fails, in the order of [`Refusal`].
///
/// `signature` has to be one of `su` under `key`; before that `su` is not read. The text of
/// a quote whose term `vu` is not after `t` is not in the answer.
///
/// This is step (a) of ADR-0014 and no more. The caller itself makes sure that `t` is not
/// before the watermark, that the policy is fresh at `t` unless the whole unit is withheld,
/// and that the policy allows each quote to be shown.
pub fn verify<'a>(
    su: &'a [u8],
    signature: &[u8; 64],
    key: &ReleaseKey,
    expected: &Expected,
    t: u64,
) -> Result<Unit<'a>, Refusal> {
    if !key.signed(su, signature) {
        return Err(Refusal::Signature);
    }
    let SignedUnit {
        meta,
        mut unit,
        dreq,
        key_id,
    } = read::signed_unit(su).ok_or(Refusal::Format)?;
    if key_id != key.id() {
        return Err(Refusal::Key);
    }
    if (meta.ns, meta.schema, meta.c) != (DEVICE, SCHEMA, expected.context) {
        return Err(Refusal::Context);
    }
    if (meta.rqid, dreq) != (expected.rqid, expected.dreq) {
        return Err(Refusal::Request);
    }
    if meta.ppid != expected.ppid {
        return Err(Refusal::Policy);
    }
    if t < meta.t_s {
        return Err(Refusal::Time);
    }
    if let Unit::Released(items) = &mut unit {
        for Item { content, .. } in items {
            if matches!(content, Content::Quote(quote) if t >= quote.vu) {
                *content = Content::Expired;
            }
        }
    }
    Ok(unit)
}

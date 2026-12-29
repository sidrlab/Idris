// SPDX-License-Identifier: MPL-2.0
//! Boundaries of extended grapheme clusters, asked about one place of a window
//! of a text (contract docs/specs/graphemes.md): the implementation of
//! [`Graphemes`] that schema 1 of the manifest fixes.
//!
//! The rules GB1–GB999 are those of [UAX #29, revision 49], the classes of scalars
//! come from the files in ucd/. The one dependency is `idris-evidence-core`, for the
//! trait; tools/check-workspace.py enforces it. Nothing here depends on a platform
//! or the environment.
//!
//! [UAX #29, revision 49]: https://www.unicode.org/reports/tr29/tr29-49.html

// No input makes the crate panic; the same lints as in `idris-evidence-core`.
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

mod class;
#[rustfmt::skip]
mod tables;
#[cfg(test)]
mod tests;

use class::{Class, class};
use idris_evidence_core::Graphemes;

/// The boundaries of Unicode 18.0.0.
///
/// Once an object of schema 1 exists, no answer of this type may change, not
/// even a wrong one: released units are checked against it. A correction or
/// another version of Unicode is a new type and a new schema.
#[derive(Clone, Copy, Debug)]
pub struct Unicode18;

impl Graphemes for Unicode18 {
    /// Is there a boundary between `win[j - 1]` and `win[j]`?
    ///
    /// The window is a part of a longer text. With `sot` it begins where the text
    /// begins, without it at least one scalar precedes; with `eot` it ends where
    /// the text ends, without it nothing is known, not even whether more follows.
    ///
    /// `Some(v)`: UAX #29 answers `v` in every text that fits the window and the
    /// flags. `None`: two such texts have different answers. Also `None` for an
    /// empty window and for j > |win|, where there is no place to ask about.
    fn boundary(&self, win: &[char], sot: bool, eot: bool, j: usize) -> Option<bool> {
        let (left, right) = win.split_at_checked(j)?;
        match (left.split_last(), right.first()) {
            (None, None) => None,
            (None, Some(&b)) => at_start(sot, class(b)),
            (Some((&a, _)), None) => at_end(eot, class(a)),
            (Some((&a, before)), Some(&b)) => {
                joined(before, sot, class(a), class(b)).map(|joined| !joined)
            }
        }
    }
}

/// Before the first scalar `b` of the window: GB1 with `sot`. Without it only
/// Control and CR have a boundary whatever precedes (GB4, GB5). LF has none after
/// CR (GB3), any other scalar has none after Prepend (GB9b), and both have one
/// after Control.
fn at_start(sot: bool, b: Class) -> Option<bool> {
    (sot || matches!(b, Class::Control | Class::Cr)).then_some(true)
}

/// After the last scalar `a` of the window: GB2 with `eot`. Without it only
/// Control and LF have a boundary whatever follows (GB4). CR has none before LF
/// (GB3), any other scalar has none before Extend (GB9), and both have one before
/// Control.
fn at_end(eot: bool, a: Class) -> Option<bool> {
    (eot || matches!(a, Class::Control | Class::Lf)).then_some(true)
}

/// Do the rules keep the neighbours `a` and `b` in one cluster? `before` is the
/// window up to `a`. The first rule that applies decides: GB3 has to stand before
/// GB4 and GB5, these before GB9, GB9a and GB9b, and GB999 last; no other order
/// changes an answer. `None` only from the three that look back.
fn joined(before: &[char], sot: bool, a: Class, b: Class) -> Option<bool> {
    use Class::*;
    match (a, b) {
        // GB3.
        (Cr, Lf) => Some(true),
        // GB4, GB5.
        (Control | Cr | Lf, _) | (_, Control | Cr | Lf) => Some(false),
        // GB6, GB7, GB8.
        (L, L | V | Lv | Lvt) | (Lv | V, V | T) | (Lvt | T, T) => Some(true),
        // GB9 (every class with GCB=Extend, and ZWJ), GB9a, GB9b.
        (_, Extend | ExtendLinker | Zwnj | Zwj | SpacingMark) | (Prepend, _) => Some(true),
        // GB9c: Linker InCB=Extend* × Consonant. Unicode 17 wanted a consonant
        // before the linker as well, Unicode 18 does not.
        (ExtendLinker | Linker, Consonant) => Some(true),
        (Extend | Zwj, Consonant) => preceded(
            before,
            sot,
            |c| matches!(c, Extend | Zwj),
            |c| matches!(c, ExtendLinker | Linker),
        ),
        // GB11: Pictographic GCB=Extend* ZWJ × Pictographic.
        (Zwj, Pictographic) => preceded(
            before,
            sot,
            |c| matches!(c, Extend | ExtendLinker | Zwnj),
            |c| c == Pictographic,
        ),
        // GB12, GB13.
        (RegionalIndicator, RegionalIndicator) => odd_run(before, sot),
        // GB999.
        _ => Some(false),
    }
}

/// Is the last scalar of `before` that is not `skipped` a `wanted` one? If all
/// are skipped, the start of the text answers no and the edge of a window
/// answers `None`.
fn preceded(
    before: &[char],
    sot: bool,
    skipped: fn(Class) -> bool,
    wanted: fn(Class) -> bool,
) -> Option<bool> {
    let found = before
        .iter()
        .rev()
        .map(|&c| class(c))
        .find(|&c| !skipped(c));
    match found {
        Some(c) => Some(wanted(c)),
        None => sot.then_some(false),
    }
}

/// GB12, GB13: is the run of regional indicators that ends with `a` odd, so that
/// `a` begins a flag and `b` ends it? `a` is not in `before`: the run is odd
/// when `before` ends with an even number of them. A run that reaches the edge of
/// a window has an unknown length.
///
/// The run is counted to its end, without a limit: a limit would answer `None`
/// where the window decides, and would be a constant of the schema. The price is
/// time: a step for each indicator before the place, so that asking about every
/// place of a run takes the square of its length. Nothing here bounds the run, the
/// caller has to.
fn odd_run(before: &[char], sot: bool) -> Option<bool> {
    let mut odd = true;
    for &c in before.iter().rev() {
        if class(c) != Class::RegionalIndicator {
            return Some(odd);
        }
        odd = !odd;
    }
    sot.then_some(odd)
}

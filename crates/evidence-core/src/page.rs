// SPDX-License-Identifier: MPL-2.0
//! The facsimile pages of a span (cover and used of A1-r5 Def. 10.2), step QS6
//! of the gate. Positions are absolute, in the revision.

use std::cmp::Ordering;

use idris_core::{AnchorId, FacId, PageIdx, RevId, Time};

use crate::policy::revoked;
use crate::{Anchor, AnchorStatus, Manifest, Policy};

/// What the gate needs of an Anchor of the set As.
struct Piece {
    aid: AnchorId,
    off: u64,
    len: u64,
    page: PageIdx,
}

pub(crate) struct Cover {
    /// The pages in the order of the text, neighbouring equal ones merged;
    /// `None` when some position has no Anchor or two that name different pages.
    pub(crate) pages: Option<Vec<PageIdx>>,
    /// The addresses of As, strictly ascending; also when `pages` is `None`.
    pub(crate) used: Vec<AnchorId>,
}

/// cover and used of Def. 10.2 for the span [start, end), start < end: As are
/// the Anchors of `rev` and `fac` that are verified, not revoked at t and
/// share a position with the span. The work is one pass over the Anchors of `m`,
/// for each a pass over the revocations; then the length of the span times |As|,
/// and |As|² for the addresses.
pub(crate) fn cover(
    m: &Manifest,
    pi: &Policy,
    t: Time,
    rev: RevId,
    fac: FacId,
    start: u64,
    end: u64,
) -> Cover {
    let mut pieces = Vec::new();
    for a in m.anchors.iter() {
        if live(a, pi, t, rev, fac) && overlaps(a.off, a.len, start, end) {
            pieces.push(Piece {
                aid: a.aid,
                off: a.off,
                len: a.len,
                page: a.page,
            });
        }
    }
    Cover {
        pages: pages(&pieces, start, end),
        used: addresses(&pieces),
    }
}

fn live(a: &Anchor, pi: &Policy, t: Time, rev: RevId, fac: FacId) -> bool {
    matches!(a.st, AnchorStatus::Verified)
        && !revoked(&pi.rva, &a.aid, t)
        && a.rev == rev
        && a.fac == fac
}

/// p ∈ [off, off + len), without the sum, which may exceed u64.
pub(crate) fn contains(off: u64, len: u64, p: u64) -> bool {
    match p.checked_sub(off) {
        Some(d) => d < len,
        None => false,
    }
}

/// [off, off + len) and the non-empty [start, end) share a position: the later
/// of the two starts lies in both.
fn overlaps(off: u64, len: u64, start: u64, end: u64) -> bool {
    if off <= start {
        contains(off, len, start)
    } else {
        off < end && len > 0
    }
}

/// The page of the position p: at least one piece covers it, and all that do
/// name this page.
fn page_at(pieces: &[Piece], p: u64) -> Option<PageIdx> {
    let mut page = None;
    for a in pieces.iter() {
        if contains(a.off, a.len, p) {
            match page {
                None => page = Some(a.page),
                Some(g) => {
                    // In place of `!=`, see `policy`.
                    if g == a.page {
                        continue;
                    }
                    return None;
                }
            }
        }
    }
    page
}

fn pages(pieces: &[Piece], start: u64, end: u64) -> Option<Vec<PageIdx>> {
    let mut out = Vec::new();
    let mut last = None;
    let mut p = start;
    while p < end {
        let g = page_at(pieces, p)?;
        let repeated = match last {
            None => false,
            Some(x) => x == g,
        };
        if !repeated {
            out.push(g);
            last = Some(g);
        }
        // Never None: p < end.
        p = p.checked_add(1)?;
    }
    Some(out)
}

/// The addresses in ascending order without repetitions.
fn addresses(pieces: &[Piece]) -> Vec<AnchorId> {
    let mut out = Vec::new();
    let mut last = None;
    while let Some(a) = next_address(pieces, last) {
        out.push(a);
        last = Some(a);
    }
    out
}

/// x < y; in this form for the translation, see `policy`.
fn less(x: AnchorId, y: AnchorId) -> bool {
    matches!(x.cmp(&y), Ordering::Less)
}

/// The least address greater than `last`, or the least of all.
fn next_address(pieces: &[Piece], last: Option<AnchorId>) -> Option<AnchorId> {
    let mut best: Option<AnchorId> = None;
    for a in pieces.iter() {
        let after = match last {
            None => true,
            Some(x) => less(x, a.aid),
        };
        let better = match best {
            None => true,
            Some(b) => less(a.aid, b),
        };
        if after && better {
            best = Some(a.aid);
        }
    }
    best
}

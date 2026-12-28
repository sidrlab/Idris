// SPDX-License-Identifier: MPL-2.0
//! The check of the manifest as a whole: WF_K of A1-r5 Def. 3.4, step G2 of
//! the gate. Positions are absolute, in the revision. Loops and comparisons
//! are written out in the forms that Aeneas translates, see `policy`.

use idris_core::{EvId, ObjId, RevId};

use crate::boundary::{Graphemes, Window, window};
use crate::{Anchor, Entry, Manifest};

/// What the conditions between entries need of one of them, after K3.
struct Frame {
    id: EvId,
    rev: RevId,
    obj: ObjId,
    rlen: Option<u64>,
    /// lo(e) and hi(e) of Def. 3.2: `w` holds the scalars [lo, hi) of the
    /// revision.
    lo: u64,
    hi: u64,
    w: Window,
}

/// wf_K(M) of Def. 3.4: K1, K3, K4, K5 and K7. The rest holds by type: K2 by
/// `char`, the widths of K8 by `u64`, `Digest` and `Vec`. K6 is a number without
/// a condition: that verified Anchors name one page is checked for each quote.
///
/// The work: the pairs of entries, for a pair of one revision times the common
/// part of their windows; every confirmed boundary, a repeated one too, times
/// the number of entries; the pairs of Anchors and every Anchor times the number
/// of entries.
pub(crate) fn well_formed<G: Graphemes>(g: &G, m: &Manifest) -> bool {
    let Some(frames) = frames(g, &m.entries) else {
        return false;
    };
    for e in m.entries.iter() {
        if !attested(g, e, &frames) {
            return false;
        }
    }
    anchored(&m.anchors, &frames)
}

/// The frames of the entries, in order; `None` when these violate K1, K3, K4 or
/// K7(c). A pair is compared once: K1, K4 and K7(c) do not depend on its order,
/// and an entry agrees with itself, since `g` is pure.
fn frames<G: Graphemes>(g: &G, l: &[Entry]) -> Option<Vec<Frame>> {
    let mut out = Vec::new();
    for e in l.iter() {
        let f = frame(e)?;
        if !joins(g, &out, &f) {
            return None;
        }
        out.push(f);
    }
    Some(out)
}

/// `None` when K3 fails: the left context starts before the revision, or hi(e)
/// exceeds u64 or the known length. The window is assembled last: after K3 its
/// length hi - lo fits into u64, before K3 nothing bounds it.
fn frame(e: &Entry) -> Option<Frame> {
    let lo = e.base.checked_sub(e.cl.len() as u64)?;
    let end = e.base.checked_add(e.txt.len() as u64)?;
    let hi = end.checked_add(e.cr.len() as u64)?;
    if !within(hi, e.rlen) {
        return None;
    }
    Some(Frame {
        id: e.id,
        rev: e.rev,
        obj: e.obj,
        rlen: e.rlen,
        lo,
        hi,
        w: window(e),
    })
}

/// `end` does not exceed the length of the revision, if that is known.
fn within(end: u64, rlen: Option<u64>) -> bool {
    match rlen {
        None => true,
        Some(rlen) => end <= rlen,
    }
}

/// K1, K4 and K7(c) between `f` and each of `l`.
fn joins<G: Graphemes>(g: &G, l: &[Frame], f: &Frame) -> bool {
    for x in l.iter() {
        if x.id == f.id {
            return false;
        }
        if x.rev == f.rev && !coherent(g, x, f) {
            return false;
        }
    }
    true
}

/// K4 and K7(c) for two entries of one revision. A length known from one of
/// them bounds the window of the other too.
fn coherent<G: Graphemes>(g: &G, x: &Frame, y: &Frame) -> bool {
    x.obj == y.obj
        && agree(x.rlen, y.rlen)
        && within(x.hi, y.rlen)
        && within(y.hi, x.rlen)
        && overlap_agrees(g, x, y)
}

/// Two known values are equal; an unknown one contradicts nothing.
fn agree<T: PartialEq>(x: Option<T>, y: Option<T>) -> bool {
    match (x, y) {
        (Some(x), Some(y)) => x == y,
        _ => true,
    }
}

/// At every position of both windows, their ends included, the scalars (K4)
/// and the answers about a boundary (K7(c)) agree. At its end hi a window has
/// no scalar, but still an answer, so windows that only touch are compared too.
/// The start only saves work: before its lo a window has neither.
fn overlap_agrees<G: Graphemes>(g: &G, x: &Frame, y: &Frame) -> bool {
    let start = if x.lo < y.lo { y.lo } else { x.lo };
    let end = if x.hi < y.hi { x.hi } else { y.hi };
    let mut p = start;
    while p <= end {
        if !agree(at(x, p), at(y, p)) || !agree(ask(g, x, p), ask(g, y, p)) {
            return false;
        }
        let Some(next) = p.checked_add(1) else {
            // p = end = 2⁶⁴ - 1 was the last.
            return true;
        };
        p = next;
    }
    true
}

/// p - lo, the place of the position p in the window; `None` before it. For
/// p ≤ hi the place always fits into usize.
fn place(f: &Frame, p: u64) -> Option<usize> {
    let Ok(j) = usize::try_from(p.checked_sub(f.lo)?) else {
        return None;
    };
    Some(j)
}

/// at(e, p) of Def. 3.2: the scalar at the position p, `None` outside [lo, hi).
fn at(f: &Frame, p: u64) -> Option<char> {
    let x = f.w.win.get(place(f, p)?)?;
    Some(*x)
}

/// The answer of the window about a boundary at the position p. Asked only for
/// p ≤ hi; before lo the window has no answer.
fn ask<G: Graphemes>(g: &G, f: &Frame, p: u64) -> Option<bool> {
    g.boundary(&f.w.win, f.w.sot, f.w.eot, place(f, p)?)
}

/// K7(a) and K7(b) for the boundaries that `e` confirms: each lies in its text,
/// the ends included, and no window of the revision denies it.
fn attested<G: Graphemes>(g: &G, e: &Entry, frames: &[Frame]) -> bool {
    for p in e.att.iter() {
        if !in_text(e, *p) || denied(g, frames, e.rev, *p) {
            return false;
        }
    }
    true
}

/// base ≤ p ≤ base + |txt|.
fn in_text(e: &Entry, p: u64) -> bool {
    match p.checked_sub(e.base) {
        Some(d) => d <= e.txt.len() as u64,
        None => false,
    }
}

/// Some window of `rev`, that of the confirming entry among them, contains the
/// position p, its ends included, and answers "no boundary" there.
fn denied<G: Graphemes>(g: &G, frames: &[Frame], rev: RevId, p: u64) -> bool {
    for f in frames.iter() {
        if f.rev == rev && f.lo <= p && p <= f.hi && matches!(ask(g, f, p), Some(false)) {
            return true;
        }
    }
    false
}

/// K1 and K5 for the Anchors.
fn anchored(l: &[Anchor], frames: &[Frame]) -> bool {
    let mut seen = Vec::new();
    for a in l.iter() {
        if listed(&seen, &a.aid) || !supported(a, frames) {
            return false;
        }
        seen.push(a.aid);
    }
    true
}

/// K5: the Anchor is not empty, its end fits into u64 and is within every known
/// length of its revision, and some entry is of that revision.
fn supported(a: &Anchor, frames: &[Frame]) -> bool {
    if a.len == 0 {
        return false;
    }
    let Some(end) = a.off.checked_add(a.len) else {
        return false;
    };
    let mut found = false;
    for f in frames.iter() {
        if f.rev == a.rev {
            if !within(end, f.rlen) {
                return false;
            }
            found = true;
        }
    }
    found
}

/// x ∈ l.
pub(crate) fn listed<T: PartialEq>(l: &[T], x: &T) -> bool {
    for y in l.iter() {
        if y == x {
            return true;
        }
    }
    false
}

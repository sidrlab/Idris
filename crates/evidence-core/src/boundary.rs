// SPDX-License-Identifier: MPL-2.0
//! Grapheme boundaries of an Entry (A1-r5 §4), step QS3 of the gate.

use crate::Entry;
use crate::span::append;

/// The parameter gbw of the model (Def. 4.1): is there a boundary of extended
/// grapheme clusters between `win[j - 1]` and `win[j]`? `sot` and `eot` say
/// that the window starts and ends the whole revision. `Some` must be the truth
/// about the revision, whatever lies beyond the window; `None` means that the
/// window does not decide.
///
/// The gate asks for 0 ≤ j ≤ |win| only. In a window with a scalar there is a
/// boundary at j = 0 with `sot` and at j = |win| with `eot`. Without the flag the
/// neighbour is not in the window, and the answer is `Some` only when the other
/// scalar decides alone. An empty window decides nothing, with any flags: `None`.
///
/// The caller promises a pure function that answers on every input, of the
/// Unicode version fixed by the schema of the manifest.
pub trait Graphemes {
    fn boundary(&self, win: &[char], sot: bool, eot: bool, j: usize) -> Option<bool>;
}

/// The answer of [`bstat`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Boundary {
    Yes,
    No,
    Unknown,
}

/// win(e) = cl ++ txt ++ cr with sot(e) and eot(e) (Def. 3.2).
pub(crate) struct Window {
    pub(crate) win: Vec<char>,
    pub(crate) sot: bool,
    pub(crate) eot: bool,
}

pub(crate) fn window(e: &Entry) -> Window {
    let mut win = Vec::new();
    append(&mut win, &e.cl);
    append(&mut win, &e.txt);
    append(&mut win, &e.cr);
    Window {
        win,
        sot: e.cl.len() as u64 == e.base,
        eot: ends_revision(e),
    }
}

/// eot(e): rlen = Some(hi(e)), where hi(e) = base + |txt| + |cr|. A sum beyond
/// u64 exceeds every `rlen`, so `false` is exact there.
fn ends_revision(e: &Entry) -> bool {
    let Some(rlen) = e.rlen else {
        return false;
    };
    let Some(end) = e.base.checked_add(e.txt.len() as u64) else {
        return false;
    };
    let Some(hi) = end.checked_add(e.cr.len() as u64) else {
        return false;
    };
    rlen == hi
}

/// bstat(e, i) of Def. 4.2 for i ≤ |txt|, `w` being the window of `e`: the
/// answer of the oracle at |cl| + i; if it has none, `Yes` when `att` confirms
/// the position base + i and `Unknown` otherwise.
pub(crate) fn bstat<G: Graphemes>(g: &G, e: &Entry, w: &Window, i: u64) -> Boundary {
    // |cl| + i ≤ |win| fits into usize: neither refusal below is reached.
    let Some(j) = i.checked_add(e.cl.len() as u64) else {
        return Boundary::Unknown;
    };
    let Ok(j) = usize::try_from(j) else {
        return Boundary::Unknown;
    };
    match g.boundary(&w.win, w.sot, w.eot, j) {
        Some(true) => Boundary::Yes,
        Some(false) => Boundary::No,
        None => {
            if confirmed(e, i) {
                Boundary::Yes
            } else {
                Boundary::Unknown
            }
        }
    }
}

/// base + i ∈ att. A sum beyond u64 is in no `att`.
fn confirmed(e: &Entry, i: u64) -> bool {
    let Some(position) = e.base.checked_add(i) else {
        return false;
    };
    for q in e.att.iter() {
        if *q == position {
            return true;
        }
    }
    false
}

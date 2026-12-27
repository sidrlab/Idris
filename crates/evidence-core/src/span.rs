// SPDX-License-Identifier: MPL-2.0
//! Spans of the text of an Entry. Offsets and lengths count Unicode scalar
//! values and are the numbers of A1-r5: no operation here wraps or saturates.

/// Step QS2 for the span [off, off + len) of a text of `n` scalars: its end
/// off + len when 0 < len and off + len ≤ n, otherwise `None` (bad_span).
///
/// Grapheme boundaries are not checked here: that is QS3, at `off` and at the
/// end returned, both of which are at most `n`.
#[must_use]
pub fn quote_end(off: u64, len: u64, n: usize) -> Option<u64> {
    if len == 0 {
        return None;
    }
    // A sum beyond u64 exceeds every n: usize is at most 64 bits wide, so the
    // cast below keeps the value.
    let end = off.checked_add(len)?;
    (end <= n as u64).then_some(end)
}

/// The scalars [off, off + len) of `x`: exactly `len` of them when
/// off + len ≤ |x| (Lemma 2.2), otherwise `None`, never a shortened slice.
/// A span accepted by [`quote_end`] for `x.len()` always has one.
#[must_use]
pub fn slice(x: &[char], off: u64, len: u64) -> Option<&[char]> {
    // A number that does not fit into usize exceeds |x|. `let else` and not
    // `.ok()?`: Aeneas does not translate `Result::ok` (DECISION §66).
    let Ok(end) = usize::try_from(off.checked_add(len)?) else {
        return None;
    };
    let Ok(start) = usize::try_from(off) else {
        return None;
    };
    x.get(start..end)
}

/// `out.extend_from_slice(x)`; in this form for the translation, see `policy`.
pub(crate) fn append(out: &mut Vec<char>, x: &[char]) {
    for c in x.iter() {
        out.push(*c);
    }
}

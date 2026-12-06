//! Criterion 4: a selection in UTF-16 offsets of the TextRevision text →
//! Passage (offset, length) in scalars (A1-r5 §2), widened outward to grapheme
//! boundaries of the oracle.

use crate::graphemes::boundaries;

/// `None` for a collapsed, reversed or out-of-range selection.
pub fn passage_from_utf16(text: &str, start16: usize, end16: usize) -> Option<(u64, u64)> {
    if start16 >= end16 {
        return None;
    }
    // Scalar index containing UTF-16 unit `u`; a unit between two surrogates
    // belongs to the scalar it splits.
    let mut start = None;
    let mut end = None;
    let mut u = 0;
    for (i, c) in text.chars().enumerate() {
        let next = u + c.len_utf16();
        if start.is_none() && start16 < next {
            start = Some(i); // floor to the scalar's start
        }
        if end.is_none() && end16 <= next && end16 > u {
            end = Some(i + 1); // ceil to the scalar's end
        }
        u = next;
    }
    if end16 > u {
        return None;
    }
    let (start, end) = (start?, end?);
    let b = boundaries(text);
    let lo = *b.iter().rev().find(|&&x| x <= start)?;
    let hi = *b.iter().find(|&&x| x >= end)?;
    Some((lo as u64, (hi - lo) as u64))
}

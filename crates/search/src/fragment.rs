// SPDX-License-Identifier: MPL-2.0
//! The fragment that the list shows around an occurrence.

use crate::boundaries::Boundaries;
use std::ops::Range;

/// A longer fragment is cut.
const LIMIT: usize = 600;
/// The most that a cut leaves before the start of the occurrence.
const BEFORE: usize = 200;
/// The most that a cut leaves after the start of the occurrence, unless it is longer.
const AFTER: usize = 400;

/// The sentences in which `occurrence` lies, widened to whole graphemes. If that is more
/// than 600 scalars, a side that is too long is cut at the farthest edge of a word in
/// reach, and at the farthest boundary of a grapheme if there is no word. The occurrence
/// is always inside.
pub(crate) fn around(
    occurrence: &Range<usize>,
    text: &[char],
    sentences: &[Range<usize>],
    boundaries: &Boundaries,
) -> Range<usize> {
    let &Range { start: a, end: b } = occurrence;
    // Between sentences there are only spaces, and an occurrence has another scalar.
    let first = sentences.partition_point(|s| s.end <= a);
    let after = sentences.partition_point(|s| s.start < b);
    let inside = sentences.get(first..after).unwrap_or_default();
    let start = inside.first().map_or(a, |s| s.start);
    let end = inside.last().map_or(b, |s| s.end);
    let Range { mut start, mut end } = boundaries.widen(start..end);

    if end.saturating_sub(start) <= LIMIT {
        return start..end;
    }
    let space = |place: usize| text.get(place).is_some_and(|c| c.is_whitespace());
    // Is there a space on one side of the boundary only: before it, or after it?
    let word_starts = |place: &&usize| space(place.saturating_sub(1)) && !space(**place);
    let word_ends = |place: &&usize| !space(place.saturating_sub(1)) && space(**place);
    if a.saturating_sub(start) > BEFORE {
        let reach = boundaries.within(a.saturating_sub(BEFORE)..=a);
        start = *reach
            .iter()
            .find(word_starts)
            .or(reach.first())
            .unwrap_or(&a);
    }
    if end.saturating_sub(a) > AFTER {
        // Empty if the occurrence itself goes farther: then it ends the fragment.
        let reach = boundaries.within(b..=a.saturating_add(AFTER));
        end = *reach.iter().rfind(word_ends).or(reach.last()).unwrap_or(&b);
    }
    start..end
}

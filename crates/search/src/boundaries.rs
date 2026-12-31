// SPDX-License-Identifier: MPL-2.0
//! The boundaries of graphemes of a whole text.

use idris_evidence_core::Graphemes;
use idris_graphemes::Unicode18;
use std::ops::{Range, RangeInclusive};

/// In ascending order, 0 and the end of the text among them.
pub(crate) struct Boundaries(Vec<usize>);

impl Boundaries {
    /// Each question is asked over the text from the last boundary on, as if the text began
    /// there. The answer is that of the whole text: the rules that look back (GB9c, GB11,
    /// GB12) do so inside one grapheme, or over whole flags. Asked over the whole text, a
    /// place in a run of flags would cost the length of the run before it.
    pub(crate) fn new(text: &[char]) -> Boundaries {
        let mut found = vec![0];
        let (mut start, mut rest) = (0_usize, text);
        for place in 1..=text.len() {
            let length = place.saturating_sub(start);
            if Unicode18.boundary(rest, true, true, length) == Some(true) {
                found.push(place);
                start = place;
                rest = rest.get(length..).unwrap_or_default();
            }
        }
        Boundaries(found)
    }

    /// The smallest place of whole graphemes around `place`, which is in the text.
    pub(crate) fn widen(&self, place: Range<usize>) -> Range<usize> {
        let Range { start, end } = place;
        let after = self.0.partition_point(|&b| b <= start);
        let before = self.0.get(..after).and_then(<[usize]>::last);
        let next = self.0.partition_point(|&b| b < end);
        // Neither is missing: 0 and the end of the text are boundaries.
        *before.unwrap_or(&start)..*self.0.get(next).unwrap_or(&end)
    }

    /// The boundaries in `reach`.
    pub(crate) fn within(&self, reach: RangeInclusive<usize>) -> &[usize] {
        let from = self.0.partition_point(|b| b < reach.start());
        let to = self.0.partition_point(|b| b <= reach.end());
        self.0.get(from..to).unwrap_or_default()
    }
}

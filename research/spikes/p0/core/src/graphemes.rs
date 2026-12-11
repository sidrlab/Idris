//! Grapheme boundary oracle gbw (A1-r5, Def. 4.1) over a whole text: ICU4X
//! `icu_segmenter` with its compiled data. U is the Unicode version of that data.
//!
//! `new_neo` (V2 data, feature `unstable`), not `new` (V1): with ICU4X 2.4.0
//! only V2 passes GraphemeBreakTest of U; V1 misses the GB9c changes.

use icu_segmenter::GraphemeClusterSegmenter;

/// Unicode version U of the oracle's data (A1-r5 §4, decision §8.8).
pub const UNICODE_VERSION: &str = icu_segmenter_data::unicode_tag!();

/// Extended grapheme cluster boundaries of `text` as scalar offsets,
/// including 0 and the text length (sot and eot).
pub fn boundaries(text: &str) -> Vec<usize> {
    let mut out = Vec::new();
    let mut bytes = text.char_indices().map(|(b, _)| b).peekable();
    let mut scalar = 0;
    for b in GraphemeClusterSegmenter::new_neo().segment_str(text) {
        while bytes.next_if(|&x| x < b).is_some() {
            scalar += 1;
        }
        out.push(scalar);
    }
    if out.is_empty() {
        out.push(0);
    }
    out
}

/// [`boundaries`] as UTF-16 offsets (what DOM offsets count).
pub fn boundaries_utf16(text: &str) -> Vec<usize> {
    let mut at16 = Vec::with_capacity(text.len() + 1);
    let mut u = 0;
    for c in text.chars() {
        at16.push(u);
        u += c.len_utf16();
    }
    at16.push(u);
    boundaries(text).into_iter().map(|s| at16[s]).collect()
}

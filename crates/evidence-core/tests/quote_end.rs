// SPDX-License-Identifier: MPL-2.0
//! Step QS2 of A1-r5: a span is refused when len = 0 or off + len > |e.txt|,
//! the sum taken in the natural numbers. Expected values are written out from
//! that condition.

use idris_evidence_core::gate_parts::quote_end;

#[test]
fn empty_text_has_no_quotable_span() {
    assert_eq!(quote_end(0, 0, 0), None);
    assert_eq!(quote_end(0, 1, 0), None);
    assert_eq!(quote_end(1, 0, 0), None);
}

#[test]
fn zero_length_is_refused_at_every_offset() {
    for off in [0, 1, 4, 5, 6, u64::MAX] {
        assert_eq!(quote_end(off, 0, 5), None, "off {off}");
    }
}

#[test]
fn span_may_end_exactly_at_the_end_of_the_text() {
    assert_eq!(quote_end(0, 5, 5), Some(5));
    assert_eq!(quote_end(2, 3, 5), Some(5));
    assert_eq!(quote_end(4, 1, 5), Some(5));
}

#[test]
fn span_one_scalar_past_the_end_is_refused() {
    assert_eq!(quote_end(0, 6, 5), None);
    assert_eq!(quote_end(2, 4, 5), None);
    assert_eq!(quote_end(4, 2, 5), None);
}

#[test]
fn offset_at_the_end_of_the_text_is_refused() {
    assert_eq!(quote_end(5, 1, 5), None);
}

#[test]
fn a_text_of_three_scalars_has_exactly_six_quotable_spans() {
    let mut found = vec![];
    for off in 0..=5 {
        for len in 0..=5 {
            if let Some(end) = quote_end(off, len, 3) {
                found.push((off, len, end));
            }
        }
    }
    assert_eq!(
        found,
        [
            (0, 1, 1),
            (0, 2, 2),
            (0, 3, 3),
            (1, 1, 2),
            (1, 2, 3),
            (2, 1, 3)
        ]
    );
}

#[test]
fn sum_beyond_u64_is_refused_and_does_not_wrap() {
    // In u64 these sums wrap to 0, 1, 3 and 2^64 - 2.
    assert_eq!(quote_end(u64::MAX, 1, 5), None);
    assert_eq!(quote_end(u64::MAX, 2, 5), None);
    assert_eq!(quote_end(4, u64::MAX, 5), None);
    assert_eq!(quote_end(u64::MAX, u64::MAX, usize::MAX), None);
}

#[test]
fn sum_beyond_u64_is_refused_for_the_longest_text_and_does_not_saturate() {
    // A saturated sum is 2^64 - 1, not greater than this N.
    assert_eq!(quote_end(u64::MAX, 1, usize::MAX), None);
    assert_eq!(quote_end(1, u64::MAX, usize::MAX), None);
}

#[test]
fn numbers_are_not_narrowed_to_32_bits() {
    // The low 32 bits of off, of len and of the sum would fit into N = 1.
    assert_eq!(quote_end(1 << 32, 1, 1), None);
    assert_eq!(quote_end(0, (1 << 32) + 1, 1), None);
    assert_eq!(quote_end(u64::from(u32::MAX), 2, 1), None);
}

#[test]
#[cfg(target_pointer_width = "64")]
fn long_texts_keep_their_full_length() {
    // The low 32 bits of N = 2^32 are 0.
    assert_eq!(quote_end(0, 1, 1 << 32), Some(1));
    assert_eq!(quote_end(1 << 32, 1, (1 << 32) + 1), Some((1 << 32) + 1));
    assert_eq!(quote_end(u64::MAX - 1, 1, usize::MAX), Some(u64::MAX));
}

#[test]
fn span_that_cuts_a_grapheme_cluster_passes_this_step() {
    // Beh with fatha is one cluster of two scalars. Refusing its half is QS3,
    // which looks at the boundary status of off and of the end returned here.
    let txt = ['ب', '\u{064E}'];
    assert_eq!(quote_end(0, 1, txt.len()), Some(1));
    assert_eq!(quote_end(1, 1, txt.len()), Some(2));
}

// SPDX-License-Identifier: MPL-2.0
//! slice(x, off, len) = take len (drop off x) of A1-r5 §1 for off + len ≤ |x|
//! (Lemma 2.2), `None` for every other span. Expected scalars are written out.

use idris_evidence_core::gate_parts::slice;

/// Scalars of 2, 1, 1, 3 and 4 bytes in UTF-8: a byte offset is not an index.
const MIXED: [char; 5] = ['é', 'A', 'B', '€', '😀'];

#[test]
fn whole_text_is_its_own_slice() {
    assert_eq!(slice(&MIXED, 0, 5), Some(&['é', 'A', 'B', '€', '😀'][..]));
}

#[test]
fn first_and_last_scalars_are_sliced() {
    assert_eq!(slice(&MIXED, 0, 1), Some(&['é'][..]));
    assert_eq!(slice(&MIXED, 4, 1), Some(&['😀'][..]));
}

#[test]
fn offset_and_length_count_scalars_not_bytes() {
    // Byte 2 of "éAB" is A.
    assert_eq!(slice(&['é', 'A', 'B'], 2, 1), Some(&['B'][..]));
    assert_eq!(slice(&MIXED, 1, 3), Some(&['A', 'B', '€'][..]));
    assert_eq!(slice(&MIXED, 3, 2), Some(&['€', '😀'][..]));
}

#[test]
fn combining_mark_is_a_scalar_of_its_own() {
    // Beh, fatha, teh: cutting the cluster is refused by QS3, not here.
    let x = ['ب', '\u{064E}', 'ت'];
    assert_eq!(slice(&x, 0, 2), Some(&['ب', '\u{064E}'][..]));
    assert_eq!(slice(&x, 1, 1), Some(&['\u{064E}'][..]));
}

#[test]
fn span_past_the_end_is_none_and_not_shortened() {
    // The model's total slice gives B for the first of these.
    assert_eq!(slice(&['A', 'B'], 1, 2), None);
    assert_eq!(slice(&['A', 'B'], 0, 3), None);
    assert_eq!(slice(&['A', 'B'], 2, 1), None);
    assert_eq!(slice(&['A', 'B'], 3, 1), None);
    assert_eq!(slice(&[], 0, 1), None);
}

#[test]
fn zero_length_gives_the_empty_slice_up_to_the_end_of_the_text() {
    let empty: &[char] = &[];
    assert_eq!(slice(&['A', 'B'], 0, 0), Some(empty));
    assert_eq!(slice(&['A', 'B'], 2, 0), Some(empty));
    assert_eq!(slice(&[], 0, 0), Some(empty));
    assert_eq!(slice(&['A', 'B'], 3, 0), None);
}

#[test]
fn sums_beyond_u64_are_none() {
    assert_eq!(slice(&['A', 'B'], u64::MAX, 1), None);
    // In u64 this sum wraps to 1.
    assert_eq!(slice(&['A', 'B'], 2, u64::MAX), None);
    assert_eq!(slice(&['A', 'B'], u64::MAX, u64::MAX), None);
}

#[test]
fn numbers_are_not_narrowed_to_32_bits() {
    // The low 32 bits of these spans are (0, 1), (0, 1) and (1, 0).
    assert_eq!(slice(&['A', 'B'], 1 << 32, 1), None);
    assert_eq!(slice(&['A', 'B'], 0, (1 << 32) + 1), None);
    assert_eq!(slice(&['A', 'B'], (1 << 32) + 1, 0), None);
}

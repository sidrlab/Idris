//! Criterion 4, seam 4a: a DOM selection given as UTF-16 offsets into the
//! TextRevision text becomes (offset, length) in scalars; an end inside a
//! grapheme cluster moves outward to the nearest boundary. Expected values
//! are worked out by hand.

use spike_core::passage::passage_from_utf16;

// ب ِ س ْ م ِ : clusters [0,2) [2,4) [4,6), all BMP.
const BISMI: &str = "\u{0628}\u{0650}\u{0633}\u{0652}\u{0645}\u{0650}";

#[test]
fn ends_inside_a_cluster_move_outward() {
    assert_eq!(passage_from_utf16(BISMI, 0, 1), Some((0, 2))); // letter without its kasra
    assert_eq!(passage_from_utf16(BISMI, 1, 3), Some((0, 4)));
    assert_eq!(passage_from_utf16(BISMI, 2, 4), Some((2, 2)));
    assert_eq!(passage_from_utf16(BISMI, 5, 6), Some((4, 2))); // only the last kasra
    assert_eq!(passage_from_utf16(BISMI, 0, 6), Some((0, 6)));
}

#[test]
fn utf16_offsets_become_scalar_offsets() {
    // a 𞸀 b: U+1EE00 is two UTF-16 units; scalars a=0, 𞸀=1, b=2.
    let t = "a\u{1EE00}b";
    assert_eq!(passage_from_utf16(t, 1, 3), Some((1, 1)));
    assert_eq!(passage_from_utf16(t, 3, 4), Some((2, 1)));
    // An end between the two surrogates is inside the scalar: outward.
    assert_eq!(passage_from_utf16(t, 2, 4), Some((1, 2)));
    assert_eq!(passage_from_utf16(t, 0, 2), Some((0, 2)));
}

#[test]
fn a_ligature_is_not_a_cluster() {
    // لا is one glyph in Amiri but two clusters: half the ligature is a passage.
    let t = "\u{0644}\u{0627}";
    assert_eq!(passage_from_utf16(t, 0, 1), Some((0, 1)));
    assert_eq!(passage_from_utf16(t, 1, 2), Some((1, 1)));
}

#[test]
fn mixed_direction_and_controls_are_logical_offsets() {
    // "abc " + بِسْمِ + " 123": logical order, whatever the display order.
    let t = format!("abc {BISMI} 123");
    assert_eq!(passage_from_utf16(&t, 2, 6), Some((2, 4))); // c, space, بِ
    assert_eq!(passage_from_utf16(&t, 2, 5), Some((2, 4))); // ends after ب, before its kasra
    // a0 b1 c2 _3 ب4 ِ5 س6 ْ7 م8 ِ9 _10 1₁₁ 2₁₂ 3₁₃
    assert_eq!(passage_from_utf16(&t, 10, 13), Some((10, 3))); // space 1 2
    assert_eq!(passage_from_utf16(&t, 9, 12), Some((8, 4))); // from the last kasra: back to م
    // RLE is Control: a boundary on each side, so it is its own cluster.
    let t = "\u{0628}\u{0650}\u{202B}x\u{202C}";
    assert_eq!(passage_from_utf16(t, 1, 3), Some((0, 3)));
    assert_eq!(passage_from_utf16(t, 2, 3), Some((2, 1)));
}

#[test]
fn no_passage_for_a_collapsed_reversed_or_outside_selection() {
    assert_eq!(passage_from_utf16(BISMI, 3, 3), None);
    assert_eq!(passage_from_utf16(BISMI, 4, 2), None);
    assert_eq!(passage_from_utf16(BISMI, 0, 7), None);
    assert_eq!(passage_from_utf16("", 0, 0), None);
}

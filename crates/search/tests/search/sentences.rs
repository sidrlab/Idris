// SPDX-License-Identifier: MPL-2.0
//! Where a sentence ends, seen by the fragment around an occurrence.

use crate::{find, places};

#[test]
fn a_fragment_is_the_sentence_of_the_occurrence() {
    let text = "قال زيد. جاء عمرو. ذهب بكر.";
    assert_eq!(find(text, "زيد"), [(0, 8, vec![(4, 3, true)])]);
    assert_eq!(find(text, "عمرو"), [(9, 9, vec![(4, 4, true)])]);
    assert_eq!(find(text, "بكر"), [(19, 8, vec![(4, 3, true)])]);
}

#[test]
fn each_of_the_five_signs_ends_a_sentence() {
    for sign in [".", "؟", "?", "!", "۔"] {
        assert_eq!(places(&format!("قال{sign} ثم"), "قال"), [(0, 4)], "{sign}");
    }
    for sign in ["؛", "،", ":", "…"] {
        assert_eq!(places(&format!("قال{sign} ثم"), "قال"), [(0, 7)], "{sign}");
    }
}

#[test]
fn a_sentence_ends_only_before_a_space_or_the_end_of_the_text() {
    assert_eq!(places("طوله 3.14 مترا. ثم", "طوله"), [(0, 15)]);
    assert_eq!(places("قال.\nثم", "قال"), [(0, 4)]);
    assert_eq!(places("قال.", "قال"), [(0, 4)]);
    assert_eq!(places("قال.ثم جاء", "قال"), [(0, 10)]);
}

#[test]
fn closing_signs_after_the_end_are_in_the_sentence() {
    for sign in ["»", ")", "]", "”", "\""] {
        assert_eq!(
            places(&format!("قال نعم.{sign} ثم"), "نعم"),
            [(0, 9)],
            "{sign}"
        );
    }
    assert_eq!(places("(«قال نعم.») ثم", "نعم"), [(0, 12)]);
    // An opening sign is not one of them, and a closing sign alone ends nothing.
    assert_eq!(places("قال.( ثم", "قال"), [(0, 8)]);
    assert_eq!(places("(قال) ثم", "قال"), [(0, 8)]);
}

#[test]
fn a_row_of_signs_ends_one_sentence() {
    assert_eq!(places("قال؟! ثم", "قال"), [(0, 5)]);
    assert_eq!(places("قال؟! ثم", "ثم"), [(6, 2)]);
    assert_eq!(places("قال.؟. ثم", "قال"), [(0, 6)]);
}

#[test]
fn an_ellipsis_does_not_end_a_sentence() {
    for row in ["..", "...", "؟..", "..!"] {
        let len = 6 + row.chars().count();
        assert_eq!(places(&format!("قال{row} ثم"), "قال"), [(0, len)], "{row}");
    }
}

#[test]
fn an_ellipsis_with_a_closing_sign_does_not_end_a_sentence() {
    assert_eq!(places("(قال..) ثم", "قال"), [(0, 10)]);
}

/// What stands before a space says nothing about the signs after it.
#[test]
fn a_space_parts_the_signs() {
    assert_eq!(places("قال. ) ثم", "ثم"), [(5, 4)]);
    assert_eq!(places("قال.. . ثم", "قال"), [(0, 7)]);
}

/// A closing sign parts two rows: each is judged alone.
#[test]
fn a_row_ends_at_a_closing_sign() {
    assert_eq!(places("قال.). ثم", "قال"), [(0, 6)]);
    assert_eq!(places("قال..). ثم", "قال"), [(0, 7)]);
}

#[test]
fn the_end_of_the_text_ends_the_last_sentence() {
    assert_eq!(places("قال. ثم جاء", "جاء"), [(5, 6)]);
    assert_eq!(places("قال. ثم جاء \n", "جاء"), [(5, 6)]);
}

#[test]
fn the_spaces_around_a_sentence_are_not_in_it() {
    assert_eq!(places(" \n قال. \n\n ثم جاء. ", "قال"), [(3, 4)]);
    assert_eq!(places(" \n قال. \n\n ثم جاء. ", "جاء"), [(11, 7)]);
}

#[test]
fn an_occurrence_across_an_end_takes_both_sentences() {
    let text = "قال زيد. جاء عمرو. ذهب بكر.";
    assert_eq!(find(text, "زيد. جاء"), [(0, 18, vec![(4, 8, true)])]);
}

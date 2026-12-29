// SPDX-License-Identifier: MPL-2.0
//! The examples agreed with the owner, docs/specs/graphemes-examples.md, row by
//! row. Scalars that do not show are written by number.

use crate::boundary;

const YES: Option<bool> = Some(true);
const NO: Option<bool> = Some(false);
const UNDECIDED: Option<bool> = None;

#[track_caller]
fn check(text: &str, sot: bool, eot: bool, answers: &[(usize, Option<bool>)]) {
    let win: Vec<char> = text.chars().collect();
    for &(j, expected) in answers {
        assert_eq!(
            boundary(&win, sot, eot, j),
            expected,
            "place {j} of {win:?}"
        );
    }
}

/// "The whole text is known".
#[track_caller]
fn whole(text: &str, answers: &[(usize, Option<bool>)]) {
    check(text, true, true, answers);
}

/// "Only a fragment is visible": something precedes it, what follows is unknown.
#[track_caller]
fn fragment(text: &str, answers: &[(usize, Option<bool>)]) {
    check(text, false, false, answers);
}

#[test]
fn a_mark_belongs_to_its_letter() {
    // بِسْمِ: ba, kasra, sin, sukun, mim, kasra.
    whole(
        "\u{0628}\u{0650}\u{0633}\u{0652}\u{0645}\u{0650}",
        &[(1, NO), (2, YES)],
    );
    // اللّٰه: alif, lam, lam, shadda, superscript alif, ha.
    whole(
        "\u{0627}\u{0644}\u{0644}\u{0651}\u{0670}\u{0647}",
        &[(3, NO), (4, NO)],
    );
    // A space and a fatha.
    whole(" \u{064E}", &[(1, NO)]);
}

#[test]
fn letters_are_apart_even_in_a_ligature_or_around_a_tatweel() {
    whole("\u{0644}\u{0627}", &[(1, YES)]);
    whole(
        "\u{0643}\u{062A}\u{0640}\u{0627}\u{0628}",
        &[(2, YES), (3, YES)],
    );
}

#[test]
fn the_end_of_ayah_keeps_the_first_digit() {
    whole("\u{06DD}\u{0661}\u{0662}", &[(1, NO), (2, YES)]);
}

#[test]
fn a_joiner_belongs_to_the_letter_before_it() {
    whole("\u{0645}\u{06CC}\u{200C}\u{062E}", &[(2, NO), (3, YES)]);
    whole("\u{0647}\u{200D}\u{0645}", &[(1, NO), (2, YES)]);
}

#[test]
fn controls_and_line_ends_stand_alone_but_cr_lf_is_one() {
    whole("\u{0628}\u{200F}\u{064E}", &[(1, YES), (2, YES)]);
    whole("\u{0628}\r\n\u{0628}", &[(1, YES), (2, NO), (3, YES)]);
}

#[test]
fn a_flag_is_a_pair() {
    whole(
        "\u{1F1F8}\u{1F1E6}\u{1F1EA}\u{1F1EC}",
        &[(1, NO), (2, YES), (3, NO)],
    );
}

#[test]
fn a_text_starts_and_ends_at_a_boundary() {
    for text in [
        "\u{0628}",
        "\u{064E}",
        "\u{064E}\u{0628}",
        "\r",
        "\n",
        "\u{1F1F8}",
        "\u{06DD}",
    ] {
        whole(text, &[(0, YES), (text.chars().count(), YES)]);
    }
}

#[test]
fn a_word_without_context_is_undecided_at_its_edges() {
    let word = "\u{0645}\u{062D}\u{0645}\u{062F}";
    fragment(
        word,
        &[(0, UNDECIDED), (1, YES), (2, YES), (3, YES), (4, UNDECIDED)],
    );
    // One space on each side is enough.
    fragment(&format!(" {word} "), &[(1, YES), (5, YES)]);
    // The end of the text is known.
    check(word, false, true, &[(4, YES)]);
    // A fatha, then مد.
    fragment("\u{064E}\u{0645}\u{062F}", &[(0, UNDECIDED)]);
}

#[test]
fn a_control_at_the_edge_decides_alone_cr_and_lf_on_one_side() {
    fragment("\u{200F}\u{0628}\u{200F}", &[(0, YES), (3, YES)]);
    fragment("\n\u{0628}\n", &[(0, UNDECIDED), (3, YES)]);
    fragment("\r\u{0628}\r", &[(0, YES), (3, UNDECIDED)]);
}

#[test]
fn flags_are_undecided_until_the_start_of_the_run_is_seen() {
    fragment(
        "\u{1F1F8}\u{1F1E6}\u{1F1EA}",
        &[(1, UNDECIDED), (2, UNDECIDED)],
    );
    fragment("\u{0628}\u{1F1F8}\u{1F1E6}\u{1F1EA}", &[(2, NO), (3, YES)]);
}

#[test]
fn an_empty_fragment_is_undecided() {
    fragment("", &[(0, UNDECIDED)]);
}

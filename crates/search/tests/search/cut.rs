// SPDX-License-Identifier: MPL-2.0
//! A fragment longer than 600 scalars is cut. `هدف` is what is searched for.

use crate::{find, places};

fn letters(n: usize) -> String {
    "ا".repeat(n)
}

#[test]
fn a_fragment_is_cut_at_words() {
    let words = "كلمة ".repeat(120);
    let text = format!("{words}هدف {words}");
    assert_eq!(find(&text, "هدف"), [(400, 598, vec![(200, 3, true)])]);
}

#[test]
fn without_spaces_a_fragment_is_cut_at_graphemes() {
    let text = format!("{}هدف{}", letters(500), letters(1000));
    assert_eq!(find(&text, "هدف"), [(300, 600, vec![(200, 3, true)])]);
}

/// Pairs of a letter and its shadda; 400 and 401 before the occurrence at 601, and 1001
/// after it, are inside a pair.
#[test]
fn a_cut_does_not_split_a_grapheme() {
    let pairs = "ا\u{0651}".repeat(299);
    let text = format!("{pairs}ا\u{0651}\u{0651}هدف{pairs}");
    assert_eq!(places(&text, "هدف"), [(402, 598)]);
}

#[test]
fn a_fragment_of_600_scalars_is_not_cut() {
    let around =
        |before, after| places(&format!("{}هدف{}", letters(before), letters(after)), "هدف");
    assert_eq!(around(300, 297), [(0, 600)]);
    assert_eq!(around(0, 597), [(0, 600)]);
    // One more: only the side that is too long is cut.
    assert_eq!(around(200, 398), [(0, 600)]);
    assert_eq!(around(201, 397), [(1, 600)]);
    assert_eq!(around(0, 598), [(0, 400)]);
    assert_eq!(around(598, 0), [(398, 203)]);
}

/// The edges of a text are not edges of words, and a side that is not too long keeps them.
#[test]
fn a_side_of_exactly_the_limit_is_not_cut() {
    let text = format!("{}هدف{}", "كلمة ".repeat(40), letters(500));
    assert_eq!(places(&text, "هدف"), [(0, 600)]);
    let text = format!("{}هدف{}اا", letters(300), " كلمة".repeat(79));
    assert_eq!(places(&text, "هدف"), [(100, 600)]);
}

/// The word that begins at the occurrence is the only one in reach.
#[test]
fn a_cut_may_leave_the_occurrence_at_the_edge() {
    let text = format!("{} هدف {}", letters(300), letters(500));
    assert_eq!(find(&text, "هدف"), [(301, 3, vec![(0, 3, true)])]);
}

/// The first and the last scalar in reach: 200 before the occurrence, 400 after its start.
#[test]
fn a_word_at_the_very_limit_is_kept() {
    let text = format!(
        "{} {}هدف{} {}",
        letters(299),
        letters(200),
        letters(397),
        letters(300)
    );
    assert_eq!(places(&text, "هدف"), [(300, 600)]);
    let text = format!(
        "{} {}هدف{} {}",
        letters(299),
        letters(201),
        letters(398),
        letters(300)
    );
    // Both spaces are out of reach by one scalar.
    assert_eq!(places(&text, "هدف"), [(301, 600)]);
}

/// Between a space and the shadda that stands on it there is no boundary, so no word
/// begins there; a word does not end before the space at 250 either, it is not in reach.
#[test]
fn a_word_does_not_begin_inside_a_grapheme() {
    let text = format!(
        "{} \u{0651}{}هدف{}",
        letters(400),
        letters(98),
        letters(500)
    );
    assert_eq!(places(&text, "هدف"), [(300, 600)]);
}

/// Between two spaces no word begins or ends.
#[test]
fn a_cut_leaves_no_space_at_the_edge() {
    let text = format!(
        "{}   {}هدف{}   {}",
        letters(400),
        letters(97),
        letters(97),
        letters(500)
    );
    assert_eq!(places(&text, "هدف"), [(403, 197)]);
}

/// A run of spaces is one space of the query, however long.
#[test]
fn an_occurrence_longer_than_the_limit_is_not_cut() {
    let text = format!("{}ب{}ت{}", letters(300), " ".repeat(500), letters(300));
    assert_eq!(find(&text, "ب ت"), [(100, 702, vec![(200, 502, true)])]);
}

#[test]
fn far_occurrences_of_one_sentence_have_their_own_fragments() {
    let text = format!("هدف {}هدف", "كلمة ".repeat(200));
    assert_eq!(
        find(&text, "هدف"),
        [
            (0, 398, vec![(0, 3, true)]),
            (804, 203, vec![(200, 3, true)])
        ]
    );
}

/// The first fragment ends at 900.
#[test]
fn an_occurrence_belongs_to_a_cut_fragment_only_as_a_whole() {
    let text = |between| {
        format!(
            "{}هدف{}هدف{}",
            letters(500),
            letters(between),
            letters(1000)
        )
    };
    assert_eq!(
        find(&text(394), "هدف"),
        [(300, 600, vec![(200, 3, true), (597, 3, true)])]
    );
    assert_eq!(
        find(&text(395), "هدف"),
        [
            (300, 600, vec![(200, 3, true)]),
            (698, 600, vec![(200, 3, true)])
        ]
    );
}

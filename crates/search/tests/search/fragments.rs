// SPDX-License-Identifier: MPL-2.0
//! Which occurrence belongs to which fragment, and the order of both.

use crate::find;

#[test]
fn the_occurrences_of_one_sentence_share_a_fragment() {
    assert_eq!(
        find("قال ثم قال. وقال", "قال"),
        [
            (0, 11, vec![(0, 3, true), (7, 3, true)]),
            (12, 4, vec![(1, 3, true)])
        ]
    );
}

#[test]
fn fragments_with_an_exact_occurrence_come_first() {
    assert_eq!(
        find("قالَ أحمد. قال احمد. قال أحمد. وأحمد واحمد.", "احمد"),
        [
            (11, 9, vec![(4, 4, true)]),
            (31, 12, vec![(1, 4, false), (7, 4, true)]),
            (0, 10, vec![(5, 4, false)]),
            (21, 9, vec![(4, 4, false)]),
        ]
    );
}

/// The normalised key of the query is only its letter, the exact one goes on to the mark
/// that stands on the space.
#[test]
fn of_two_occurrences_with_one_start_the_shorter_is_first() {
    assert_eq!(
        find("ا \u{0651}ب", "ا \u{0651}"),
        [(0, 4, vec![(0, 1, false), (0, 3, true)])]
    );
}

/// The shorter occurrence builds the fragment of one sentence, and the longer is not in it.
#[test]
fn an_occurrence_that_leaves_the_previous_fragment_has_its_own() {
    assert_eq!(
        find("ا. \u{0651}ب", "ا. \u{0651}"),
        [(0, 5, vec![(0, 4, true)]), (0, 2, vec![(0, 2, false)])]
    );
}

// SPDX-License-Identifier: MPL-2.0
//! Every place that the search gives is one a quote may have: its edges are boundaries of
//! graphemes in the whole text.

use crate::{find, places};
use idris_evidence_core::Graphemes;
use idris_graphemes::Unicode18;
use idris_search::{Query, search};
use std::collections::BTreeSet;

#[test]
fn a_sentence_that_begins_with_a_mark_takes_the_space_under_it() {
    assert_eq!(
        find("قال. \u{0651}ثم جاء.", "جاء"),
        [(4, 9, vec![(5, 3, true)])]
    );
}

/// The end of ayah U+06DD joins the space after it.
#[test]
fn a_sentence_that_ends_with_a_joining_sign_takes_the_space_after_it() {
    assert_eq!(places("قال \u{06DD} ", "قال"), [(0, 6)]);
}

/// All texts of up to five scalars in which the rules of UAX #29 look at more than two:
/// a mark, a flag, a joiner with emoji, an Indic linker with a consonant. Here the question
/// is asked over the whole text, and not from the last boundary on as in the crate.
#[test]
fn an_occurrence_is_widened_to_the_graphemes_of_the_whole_text() {
    const ALPHABET: [char; 7] = [
        '\u{0651}',
        '\u{1F1F8}',
        '\u{200D}',
        '\u{1F469}',
        '\u{094D}',
        '\u{0915}',
        ' ',
    ];
    let mut texts: Vec<Vec<char>> = vec![Vec::new()];
    let mut checked = 0;
    for _ in 0..5 {
        texts = texts
            .iter()
            .flat_map(|t| ALPHABET.iter().map(move |&c| [t.as_slice(), &[c]].concat()))
            .collect();
        for text in &texts {
            let edges: Vec<usize> = (0..=text.len())
                .filter(|&j| Unicode18.boundary(text, true, true, j) == Some(true))
                .collect();
            for &c in &ALPHABET[..6] {
                let expected: BTreeSet<(usize, usize)> = (0..text.len())
                    .filter(|&i| text[i] == c)
                    .map(|i| {
                        let start = edges.iter().rfind(|&&e| e <= i).expect("a start");
                        let end = edges.iter().find(|&&e| e > i).expect("an end");
                        (*start, *end)
                    })
                    .collect();
                let query = Query::new(&c.to_string()).expect("a visible scalar");
                let mut found = Vec::new();
                for fragment in search(text, &query) {
                    let place = fragment.place;
                    assert!(edges.contains(&place.start) && edges.contains(&place.end));
                    for o in fragment.occurrences {
                        assert!(place.start <= o.place.start && o.place.end <= place.end);
                        if o.exact {
                            found.push((o.place.start, o.place.end));
                        }
                    }
                }
                let once: BTreeSet<_> = found.iter().copied().collect();
                assert_eq!(once.len(), found.len(), "{c:?} twice in {text:?}");
                assert_eq!(once, expected, "{c:?} in {text:?}");
                checked += expected.len();
            }
        }
    }
    assert!(checked > 10_000, "only {checked} occurrences");
}

/// A question about a place in a run of flags costs the length of the run before it, and
/// a grapheme may be as long as the text. Neither may make the search quadratic: it would
/// take minutes here.
#[test]
fn a_long_run_does_not_stop_the_search() {
    let flags = "\u{1F1F8}".repeat(100_001);
    let found = find(&flags, "\u{1F1F8}");
    let occurrences: usize = found.iter().map(|(_, _, o)| o.len()).sum();
    // The last indicator has no pair.
    assert!(occurrences >= 50_001);
    let marks = format!("ا{}", "\u{0651}".repeat(100_000));
    assert_eq!(
        find(&marks, "\u{0651}"),
        [(0, 100_001, vec![(0, 100_001, true)])]
    );
}

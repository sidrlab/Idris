// SPDX-License-Identifier: MPL-2.0
//! The agreed examples over the text of the pair 2832482 (docs/specs/quote-path-examples.md).
//! Their numbers come from a separate program, written by the rules of the contract.

use crate::find;

const TEXT: &str =
    include_str!("../../../../fixtures/source/islamhouse-2832482/transcription/text.txt");

/// Occurrences, exact ones among them, fragments.
#[test]
fn the_examples_find_as_much_as_agreed() {
    for (query, all, exact, fragments) in [
        ("وحروف الخفض", 1, 1, 1),
        ("ومذ ومنذ", 1, 1, 1),
        ("الأسماء", 9, 9, 9),
        ("الاسماء", 9, 0, 9),
        ("المؤنث", 6, 6, 6),
        ("المو\u{0654}نث", 6, 0, 6),
        ("الخمسة", 8, 8, 7),
        ("الخمسه", 8, 0, 7),
        ("فَالاسْمُ", 1, 0, 1),
        ("حاشا بكرا", 1, 1, 1),
        ("من", 50, 50, 37),
        ("xyz", 0, 0, 0),
        ("\u{064B}", 0, 0, 0),
    ] {
        let found = find(TEXT, query);
        let flags: Vec<bool> = found
            .iter()
            .flat_map(|(_, _, o)| o.iter().map(|&(_, _, exact)| exact))
            .collect();
        let got = (
            flags.len(),
            flags.iter().filter(|&&e| e).count(),
            found.len(),
        );
        assert_eq!(got, (all, exact, fragments), "{query}");
    }
}

#[test]
fn the_examples_are_found_where_agreed() {
    assert_eq!(find(TEXT, "وحروف الخفض"), [(139, 100, vec![(0, 11, true)])]);
    // A line of the print ends between the two words.
    assert_eq!(find(TEXT, "ومذ ومنذ"), [(139, 100, vec![(63, 8, true)])]);
    // An ellipsis begins the example of the book, `(... زيد)`.
    let places: Vec<_> = find(TEXT, "حاشا بكرا").iter().map(|f| (f.0, f.1)).collect();
    assert_eq!(places, [(9549, 100)]);
}

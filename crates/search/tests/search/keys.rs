// SPDX-License-Identifier: MPL-2.0
//! What the two keys make equal, and the place of an occurrence.

use crate::find;

/// The occurrences of `query` in `text`, which is one sentence.
#[track_caller]
fn occurrences(text: &str, query: &str) -> Vec<(usize, usize, bool)> {
    match find(text, query).as_slice() {
        [] => Vec::new(),
        [(0, _, found)] => found.clone(),
        other => panic!("{text:?} is not one sentence: {other:?}"),
    }
}

#[test]
fn nothing_is_found_in_an_empty_text() {
    assert_eq!(find("", "ا"), []);
}

#[test]
fn nothing_is_found_in_a_text_shorter_than_the_query() {
    assert_eq!(find("اب", "ابت"), []);
}

/// One space for any run of White_Space, in the text and in the query.
#[test]
fn a_run_of_spaces_is_one_space() {
    assert_eq!(occurrences("ومذ\nومنذ", "ومذ ومنذ"), [(0, 8, true)]);
    assert_eq!(
        occurrences("ومذ \r\n\u{A0}ومنذ", "ومذ\t \tومنذ"),
        [(0, 11, true)]
    );
    assert_eq!(occurrences("ومذومنذ", "ومذ ومنذ"), []);
}

#[test]
fn the_spaces_around_a_query_are_ignored() {
    assert_eq!(occurrences("قال", " \nقال  "), [(0, 3, true)]);
}

/// The spaces around a removed mark become neighbours.
#[test]
fn spaces_are_joined_after_the_marks_are_removed() {
    assert_eq!(occurrences("قد \u{0640} قال", "قد قال"), [(0, 8, false)]);
}

/// Of a mark at the edge of the query only the space next to it is left, and it goes too.
#[test]
fn a_query_is_trimmed_after_its_marks_are_removed() {
    assert_eq!(occurrences("قال", "\u{0640} قال \u{0640}"), [(0, 3, false)]);
}

#[test]
fn occurrences_may_overlap() {
    assert_eq!(occurrences("ااا", "اا"), [(0, 2, true), (1, 2, true)]);
}

/// Both keys find the place, it is one occurrence and an exact one.
#[test]
fn a_place_found_by_both_keys_is_one_exact_occurrence() {
    assert_eq!(occurrences("قال وقالَ", "قال"), [(0, 3, true), (5, 4, true)]);
}

#[test]
fn the_mark_of_the_last_letter_is_in_the_occurrence() {
    assert_eq!(occurrences("قالُ زيد", "قال"), [(0, 4, true)]);
    assert_eq!(occurrences("قَالُ زيد", "قال"), [(0, 5, false)]);
}

/// The exact key finds the mark, and the occurrence is the letter with it.
#[test]
fn a_mark_alone_is_found_by_the_exact_key() {
    assert_eq!(occurrences("كتابٌ", "\u{064C}"), [(3, 2, true)]);
    assert_eq!(occurrences("كتاب", "\u{064C}"), []);
}

#[test]
fn a_hamza_of_one_scalar_and_of_two_is_the_same_letter() {
    for (one, two) in [
        ("\u{0622}", "\u{0627}\u{0653}"),
        ("\u{0623}", "\u{0627}\u{0654}"),
        ("\u{0624}", "\u{0648}\u{0654}"),
        ("\u{0625}", "\u{0627}\u{0655}"),
        ("\u{0626}", "\u{064A}\u{0654}"),
    ] {
        let (one, two) = (format!("ب{one}ب"), format!("ب{two}ب"));
        assert_eq!(occurrences(&one, &two), [(0, 3, false)], "{one}");
        assert_eq!(occurrences(&two, &one), [(0, 4, false)], "{two}");
    }
}

#[test]
fn spellings_of_one_letter_are_equal_in_the_normalised_key() {
    for (written, typed) in [
        ('آ', 'ا'),
        ('أ', 'ا'),
        ('إ', 'ا'),
        ('ٱ', 'ا'),
        ('ؤ', 'و'),
        ('ئ', 'ي'),
        ('ى', 'ي'),
        ('ة', 'ه'),
    ] {
        let (text, query) = (format!("ب{written}ب"), format!("ب{typed}ب"));
        assert_eq!(occurrences(&text, &query), [(0, 3, false)], "{written}");
        assert_eq!(occurrences(&query, &text), [(0, 3, false)], "{written}");
    }
    // Letters of other languages, and different letters.
    for (written, typed) in [('ۀ', 'ه'), ('ۂ', 'ه'), ('ۓ', 'ي'), ('ی', 'ي'), ('ا', 'و')] {
        assert_eq!(
            occurrences(&format!("ب{written}ب"), &format!("ب{typed}ب")),
            [],
            "{written}"
        );
    }
}

/// The list of the contract, each range by its ends and by its neighbours.
#[test]
fn the_normalised_key_has_no_marks_tatweel_or_invisible_scalars() {
    let removed = [
        0x0610..=0x061A,
        0x064B..=0x065F,
        0x0670..=0x0670,
        0x06D6..=0x06DC,
        0x06DF..=0x06E4,
        0x06E7..=0x06E8,
        0x06EA..=0x06ED,
        0x0897..=0x089F,
        0x08CA..=0x08E1,
        0x08E3..=0x08FF,
        0x10ECB..=0x10ECF,
        0x10EF0..=0x10EFF,
        0x0640..=0x0640,
        0x061C..=0x061C,
        0x200B..=0x200F,
        0x202A..=0x202E,
        0x2060..=0x2064,
        0x2066..=0x2069,
        0xFEFF..=0xFEFF,
    ];
    let found = |n: u32| {
        let c = char::from_u32(n).expect("a scalar");
        !occurrences(&format!("ب{c}ب"), "بب").is_empty()
    };
    for range in removed {
        for n in range.clone() {
            assert!(found(n), "U+{n:04X} is not removed");
        }
        for n in [range.start() - 1, range.end() + 1] {
            assert!(!found(n), "U+{n:04X} is removed");
        }
    }
}

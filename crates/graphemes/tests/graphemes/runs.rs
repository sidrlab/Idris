// SPDX-License-Identifier: MPL-2.0
//! The three rules that look back, over runs longer than the enumeration of
//! `definition`: flags at every place of 1500 scalars and at the end of 100 000,
//! emoji and consonants after a run of either length. A limit up to that length or
//! a counter of 16 bits would show.

use crate::boundary;

const FLAG: char = '\u{1F1F8}';
const EMOJI: char = '\u{1F600}';
const ZWJ: char = '\u{200D}';
const ZWNJ: char = '\u{200C}';
const FATHA: char = '\u{064E}';
const VIRAMA: char = '\u{094D}';
/// InCB=Linker, but not Extend.
const LINKER: char = '\u{1CF5}';
const KA: char = '\u{0915}';
const BA: char = 'ب';
const LONG: usize = 100_001;

/// `start`, `n` times `run`, `end`.
fn text(start: &[char], run: char, n: usize, end: &[char]) -> Vec<char> {
    [start, &vec![run; n], end].concat()
}

#[test]
fn flags_are_paired_from_the_start_of_their_run() {
    for n in [1500, 1501] {
        let run = vec![FLAG; n];
        let after_a_letter = text(&[BA], FLAG, n, &[]);
        for k in 1..n {
            // GB12, GB13: after an odd number of indicators the flag goes on.
            let expected = Some(k % 2 == 0);
            assert_eq!(
                boundary(&run, true, true, k),
                expected,
                "{k} of {n}, start of text"
            );
            assert_eq!(
                boundary(&after_a_letter, false, true, 1 + k),
                expected,
                "{k} of {n}, after a letter"
            );
            assert_eq!(
                boundary(&run, false, true, k),
                None,
                "{k} of {n}, no context"
            );
        }
    }
}

#[test]
fn a_very_long_run_of_flags_is_counted_to_its_start() {
    let after_a_letter = text(&[BA], FLAG, LONG, &[]);
    for k in [LONG - 2, LONG - 1] {
        let expected = Some(k % 2 == 0);
        assert_eq!(
            boundary(&after_a_letter, false, true, 1 + k),
            expected,
            "{k}"
        );
        assert_eq!(boundary(&after_a_letter[1..], false, true, k), None, "{k}");
    }
}

/// The place before the last scalar: in a text that starts with the window,
/// and in a window with something unknown before it.
fn before_last(win: &[char]) -> (Option<bool>, Option<bool>) {
    let j = win.len() - 1;
    (boundary(win, true, true, j), boundary(win, false, true, j))
}

#[test]
fn an_emoji_is_joined_to_the_emoji_before_the_run_of_extend() {
    let end = [ZWJ, EMOJI];
    for n in [0, 1, 1500, LONG] {
        for run in [FATHA, ZWNJ, VIRAMA] {
            let joined = (Some(false), Some(false));
            assert_eq!(
                before_last(&text(&[EMOJI], run, n, &end)),
                joined,
                "{run:?} × {n}"
            );
            let apart = (Some(true), Some(true));
            assert_eq!(
                before_last(&text(&[BA], run, n, &end)),
                apart,
                "{run:?} × {n}"
            );
            // A second ZWJ is not Extend: the run ends there.
            assert_eq!(
                before_last(&text(&[EMOJI, ZWJ], run, n, &end)),
                apart,
                "{run:?} × {n}"
            );
            let unknown = (Some(true), None);
            assert_eq!(
                before_last(&text(&[], run, n, &end)),
                unknown,
                "{run:?} × {n}"
            );
        }
    }
}

#[test]
fn a_consonant_is_joined_to_the_linker_before_the_run_of_incb_extend() {
    for n in [1, 1500, LONG] {
        for run in [FATHA, ZWJ] {
            for linker in [VIRAMA, LINKER] {
                // Unicode 18: no consonant is needed before the linker.
                let joined = (Some(false), Some(false));
                assert_eq!(
                    before_last(&text(&[linker], run, n, &[KA])),
                    joined,
                    "{run:?} × {n}"
                );
                // U+200C is Extend, but its InCB is None: the run ends there.
                let apart = (Some(true), Some(true));
                assert_eq!(
                    before_last(&text(&[linker, ZWNJ], run, n, &[KA])),
                    apart,
                    "{run:?} × {n}"
                );
            }
            let apart = (Some(true), Some(true));
            assert_eq!(
                before_last(&text(&[KA], run, n, &[KA])),
                apart,
                "{run:?} × {n}"
            );
            let unknown = (Some(true), None);
            assert_eq!(
                before_last(&text(&[], run, n, &[KA])),
                unknown,
                "{run:?} × {n}"
            );
        }
    }
}

#[test]
fn a_run_may_mix_all_that_its_rule_skips() {
    let joined = (Some(false), Some(false));
    let apart = (Some(true), Some(true));
    let unknown = (Some(true), None);

    let emoji = [FATHA, ZWNJ, VIRAMA, FATHA, ZWJ, EMOJI];
    assert_eq!(before_last(&[&[EMOJI], &emoji[..]].concat()), joined);
    assert_eq!(before_last(&[&[BA], &emoji[..]].concat()), apart);
    assert_eq!(before_last(&emoji), unknown);

    let consonant = [FATHA, ZWJ, FATHA, FATHA, ZWJ, KA];
    assert_eq!(before_last(&[&[VIRAMA], &consonant[..]].concat()), joined);
    assert_eq!(before_last(&[&[KA], &consonant[..]].concat()), apart);
    assert_eq!(before_last(&consonant), unknown);
}

// SPDX-License-Identifier: MPL-2.0
//! The definition of the answer, by enumeration: the truth about every text that
//! fits the window, or `None` when two of them disagree.
//!
//! The texts tried have at most two scalars before the window and one after it, all
//! of them representatives. No longer text adds an answer: the rules see only the
//! three properties of a scalar; none looks further right than the scalar after the
//! place; and whatever a rule can find on the left (the class of the neighbour, a
//! linker or an emoji before a run, an odd or an even number of indicators) two
//! scalars before the window already give.

use std::thread;

use crate::boundary;
use crate::uax29::{REPRESENTATIVES, Scalar, is_boundary};

/// All texts of `n` scalars out of the representatives.
fn texts(n: usize) -> Vec<Vec<Scalar>> {
    (0..n).fold(vec![vec![]], |shorter, _| {
        let longer = |t: &Vec<Scalar>| REPRESENTATIVES.map(|s| [t.as_slice(), &[s]].concat());
        shorter.iter().flat_map(longer).collect()
    })
}

/// What `is_boundary` says about place `j` of the window in every text
/// left ++ win ++ right, or `None` when two texts disagree.
fn agreed(lefts: &[Vec<Scalar>], win: &[Scalar], rights: &[Vec<Scalar>], j: usize) -> Option<bool> {
    let mut agreed = None;
    for left in lefts {
        let mut text = [left, win].concat();
        for right in rights {
            text.truncate(left.len() + win.len());
            text.extend(right);
            let answer = is_boundary(&text, left.len() + j);
            if *agreed.get_or_insert(answer) != answer {
                return None;
            }
        }
    }
    agreed
}

#[test]
fn the_answer_is_what_all_texts_around_the_window_agree_on() {
    // Without sot something precedes the window; without eot something may follow.
    let nothing = texts(0);
    let before = [texts(1), texts(2)].concat();
    let after = [texts(0), texts(1)].concat();
    let windows = [texts(1), texts(2), texts(3)].concat();
    assert_eq!((before.len(), after.len()), (19 + 361, 1 + 19));
    assert_eq!(windows.len(), 19 + 361 + 6859);

    let check = |win: &[Scalar]| {
        let asked: Vec<char> = win.iter().map(|s| s.c).collect();
        for (sot, eot) in [(false, false), (false, true), (true, false), (true, true)] {
            let lefts = if sot { &nothing } else { &before };
            let rights = if eot { &nothing } else { &after };
            for j in 0..=win.len() {
                assert_eq!(
                    boundary(&asked, sot, eot, j),
                    agreed(lefts, win, rights, j),
                    "{win:?}, sot {sot}, eot {eot}, place {j}"
                );
            }
        }
    };
    let threads = thread::available_parallelism().map_or(1, usize::from);
    thread::scope(|scope| {
        for part in windows.chunks(windows.len().div_ceil(threads)) {
            scope.spawn(move || part.iter().for_each(|win| check(win)));
        }
    });
}

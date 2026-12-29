// SPDX-License-Identifier: MPL-2.0
//! Questions about no place of the window: the answer is `None`, not a panic.

use crate::boundary;

const FLAGS: [(bool, bool); 4] = [(false, false), (false, true), (true, false), (true, true)];

#[test]
fn an_empty_window_has_no_answer() {
    for (sot, eot) in FLAGS {
        for j in [0, 1, usize::MAX] {
            assert_eq!(
                boundary(&[], sot, eot, j),
                None,
                "sot {sot}, eot {eot}, {j}"
            );
        }
    }
}

#[test]
fn a_place_beyond_the_window_has_no_answer() {
    // Control and LF would decide a place at the end without looking further.
    for win in [vec!['ب'], vec!['\u{200F}'], vec!['ب', '\n']] {
        for (sot, eot) in FLAGS {
            for j in [win.len() + 1, win.len() + 2, usize::MAX] {
                assert_eq!(
                    boundary(&win, sot, eot, j),
                    None,
                    "{win:?}, sot {sot}, eot {eot}, {j}"
                );
            }
        }
    }
}

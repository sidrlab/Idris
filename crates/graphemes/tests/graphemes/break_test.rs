// SPDX-License-Identifier: MPL-2.0
//! The official test of Unicode 18.0.0.

use crate::boundary;

#[test]
fn every_line_of_the_test_file_of_unicode() {
    let file = include_str!("../../ucd/auxiliary/GraphemeBreakTest.txt");
    let mut lines = 0;
    for line in file.lines() {
        let data = line.split('#').next().expect("a first part").trim();
        if data.is_empty() {
            continue;
        }
        lines += 1;
        // Marks and scalars in turn: ÷ 0061 × 0308 ÷.
        let mut text = Vec::new();
        let mut marks = Vec::new();
        for (i, word) in data.split_whitespace().enumerate() {
            if i % 2 == 0 {
                marks.push(match word {
                    "÷" => true,
                    "×" => false,
                    other => panic!("{other} in {line}"),
                });
            } else {
                let n = u32::from_str_radix(word, 16).expect("a code point");
                text.push(char::from_u32(n).expect("a scalar"));
            }
        }
        assert_eq!(marks.len(), text.len() + 1, "{line}");
        for (j, &mark) in marks.iter().enumerate() {
            assert_eq!(
                boundary(&text, true, true, j),
                Some(mark),
                "place {j}: {line}"
            );
        }
    }
    assert_eq!(lines, 853);
}

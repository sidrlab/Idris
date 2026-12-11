//! Grapheme oracle (A1-r5 §4): ICU4X against the UCD tables of its own
//! Unicode version U, criterion 3(в), and the Arabic cases of the A1 review.
//! The UCD files are fetched by fetch.sh with pinned sha256.

use std::path::PathBuf;

use spike_core::graphemes::{UNICODE_VERSION, boundaries};

fn ucd(name: &str) -> String {
    let p: PathBuf = [
        env!("CARGO_MANIFEST_DIR"),
        "..",
        "vendor",
        "ucd-18.0.0",
        name,
    ]
    .iter()
    .collect();
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}; run ./fetch.sh", p.display()))
}

#[test]
fn unicode_version_is_the_one_of_the_ucd_files() {
    assert_eq!(UNICODE_VERSION, "18.0.0");
    assert!(ucd("GraphemeBreakTest.txt").starts_with("# GraphemeBreakTest-18.0.0.txt"));
    assert!(ucd("GraphemeBreakProperty.txt").starts_with("# GraphemeBreakProperty-18.0.0.txt"));
}

/// Every line of GraphemeBreakTest-U: ÷ marks a boundary, × its absence.
/// ICU4X 2.4.0 `new()` (V1 data) fails 10 of its 853 lines, all GB9c.
#[test]
fn oracle_passes_the_unicode_conformance_test() {
    let mut cases = 0;
    let mut failed = Vec::new();
    for line in ucd("GraphemeBreakTest.txt").lines() {
        let line = line.split('#').next().unwrap().trim();
        if line.is_empty() {
            continue;
        }
        let mut text = String::new();
        let mut want = Vec::new();
        for (i, tok) in line.split_whitespace().enumerate() {
            match tok {
                "÷" => want.push(i / 2),
                "×" => {}
                hex => text.push(char::from_u32(u32::from_str_radix(hex, 16).unwrap()).unwrap()),
            }
        }
        if boundaries(&text) != want {
            failed.push(line.to_string());
        }
        cases += 1;
    }
    assert_eq!(cases, 853, "GraphemeBreakTest-18.0.0 has 853 test lines");
    assert!(
        failed.is_empty(),
        "{} of {cases} fail: {failed:#?}",
        failed.len()
    );
}

/// Grapheme_Cluster_Break of `c` in GraphemeBreakProperty-U (Other if absent).
fn gcb(table: &str, c: char) -> String {
    for line in table.lines() {
        let line = line.split('#').next().unwrap().trim();
        let Some((range, class)) = line.split_once(';') else {
            continue;
        };
        let (lo, hi) = match range.trim().split_once("..") {
            Some((a, b)) => (a, b),
            None => (range.trim(), range.trim()),
        };
        let (lo, hi) = (
            u32::from_str_radix(lo, 16).unwrap(),
            u32::from_str_radix(hi, 16).unwrap(),
        );
        if (lo..=hi).contains(&(c as u32)) {
            return class.trim().to_string();
        }
    }
    "Other".to_string()
}

const DIRECTION_CONTROLS: [char; 12] = [
    '\u{202A}', '\u{202B}', '\u{202C}', '\u{202D}', '\u{202E}', '\u{2066}', '\u{2067}', '\u{2068}',
    '\u{2069}', '\u{200E}', '\u{200F}', '\u{061C}',
];

/// Criterion 3(в): in the tables of U the direction controls and marks are Control.
#[test]
fn direction_controls_are_control_in_the_tables_of_u() {
    let table = ucd("GraphemeBreakProperty.txt");
    for c in DIRECTION_CONTROLS {
        assert_eq!(gcb(&table, c), "Control", "U+{:04X}", c as u32);
    }
    // Control in the oracle too: a boundary on both sides, even before a haraka (GB4, GB5).
    for c in DIRECTION_CONTROLS {
        let text = format!("\u{0628}\u{064E}{c}\u{064E}\u{0628}");
        assert_eq!(boundaries(&text), vec![0, 2, 3, 4, 5], "U+{:04X}", c as u32);
    }
}

/// Arabic cases of the A1 review (A1_REVIEW §1.1, p. 4), in scalar offsets.
#[test]
fn arabic_cases_of_the_a1_review() {
    assert_eq!(boundaries("\u{0628}\u{064E}"), vec![0, 2]); // ب + fatha: one cluster
    assert_eq!(boundaries("\n\u{064E}"), vec![0, 1, 2]); // LF + fatha: two
    assert_eq!(boundaries("\u{0600}1"), vec![0, 2]); // Prepend + digit: one
    assert_eq!(boundaries("\u{0628}\u{200F}\u{064E}"), vec![0, 1, 2, 3]); // ب RLM fatha: three
    assert_eq!(boundaries("\u{0600}\u{202E}"), vec![0, 1, 2]); // Prepend + RLO: two
    assert_eq!(boundaries("\u{1F1E6}\u{1F1E8}\u{1F1EA}"), vec![0, 2, 3]); // three RI
    assert_eq!(
        boundaries("\u{1F1E6}\u{1F1E8}\u{1F1EA}\u{1F1EB}"),
        vec![0, 2, 4]
    ); // four RI
    assert_eq!(
        boundaries("\u{1F468}\u{200D}\u{1F469}\u{200D}\u{1F467}"),
        vec![0, 5]
    ); // ZWJ emoji
    assert_eq!(boundaries("\u{0915}\u{094D}\u{0937}"), vec![0, 3]); // क्ष: GB9c
    for p in ['\u{0890}', '\u{0891}', '\u{08E2}'] {
        assert_eq!(
            boundaries(&format!("{p}\u{0628}")),
            vec![0, 2],
            "Prepend U+{:04X}",
            p as u32
        );
    }
    assert_eq!(boundaries(""), vec![0]);
}

/// Boundaries in UTF-16 units, as DOM offsets count them.
#[test]
fn boundaries_in_utf16_units() {
    use spike_core::graphemes::boundaries_utf16;
    // a 𞸀 b: scalars 0 1 2 3 → UTF-16 0 1 3 4.
    assert_eq!(boundaries_utf16("a\u{1EE00}b"), vec![0, 1, 3, 4]);
    // 👨‍👩‍👧 is one cluster of 8 UTF-16 units; then x.
    assert_eq!(
        boundaries_utf16("\u{1F468}\u{200D}\u{1F469}\u{200D}\u{1F467}x"),
        vec![0, 8, 9]
    );
    assert_eq!(boundaries_utf16("\u{0628}\u{064E}"), vec![0, 2]);
}

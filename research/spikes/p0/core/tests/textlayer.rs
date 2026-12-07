//! Criterion 2, for information, seam (а): the text layer the engine extracts
//! from the text PDF is compared with the source text page by page, after
//! collapsing whitespace. Expected values are worked out by hand.

use spike_core::textlayer::{PageDiff, compare};

#[test]
fn whitespace_alone_is_no_difference() {
    let r = compare(&["ب ت\nث"], &["ب  ت\r\nث "], 5);
    assert_eq!((r.pages, r.equal), (1, 1));
    assert_eq!((r.source_chars, r.extracted_chars), (5, 5));
    assert!(r.diffs.is_empty() && r.missing.is_empty() && r.extra.is_empty());
}

#[test]
fn a_lost_haraka_is_missing() {
    // ب fatha ت → ب ت: the first difference is at char 1
    let r = compare(&["\u{0628}\u{064E}\u{062A}"], &["\u{0628}\u{062A}"], 5);
    assert_eq!((r.pages, r.equal), (1, 0));
    assert_eq!(r.missing, vec![('\u{064E}', 1)]);
    assert!(r.extra.is_empty());
    assert_eq!(
        r.diffs,
        vec![PageDiff {
            page: 0,
            at: 1,
            source: "\u{0628}\u{064E}\u{062A}".into(),
            extracted: "\u{0628}\u{062A}".into(),
        }]
    );
}

#[test]
fn a_missing_page_counts_all_its_chars() {
    let r = compare(&["ا", "ب ب"], &["ا"], 5);
    assert_eq!((r.pages, r.equal), (2, 1));
    assert_eq!(r.missing, vec![('ب', 2), (' ', 1)]);
    assert_eq!(r.diffs.len(), 1);
    assert_eq!((r.diffs[0].page, r.diffs[0].at), (1, 0));
    assert_eq!(r.diffs[0].extracted, "");
}

#[test]
fn context_around_the_first_difference() {
    let src = "abcdefghijklmnopqrstuvwxyz0123456789";
    let ext = "abcdefghijklmnopqrstUvwxyz0123456789";
    let r = compare(&[src], &[ext], 5);
    // u is char 20; context is chars 12..32
    assert_eq!(r.diffs[0].at, 20);
    assert_eq!(r.diffs[0].source, "mnopqrstuvwxyz012345");
    assert_eq!(r.diffs[0].extracted, "mnopqrstUvwxyz012345");
    assert_eq!(r.missing, vec![('u', 1)]);
    assert_eq!(r.extra, vec![('U', 1)]);
}

#[test]
fn only_the_first_diffs_are_kept() {
    let r = compare(&["a", "b", "c"], &["x", "y", "z"], 2);
    assert_eq!((r.pages, r.equal), (3, 0));
    let pages: Vec<usize> = r.diffs.iter().map(|d| d.page).collect();
    assert_eq!(pages, vec![0, 1]);
    // counts tie at 1: sorted by char
    assert_eq!(r.missing, vec![('a', 1), ('b', 1), ('c', 1)]);
}

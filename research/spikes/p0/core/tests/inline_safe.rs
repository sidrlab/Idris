//! Criterion 3(г), Rust side: inline_safe by A1-r5, Def. 4.3. Expected values
//! are worked out by hand from the definition.

use spike_core::bidi::inline_safe;

const LRI: char = '\u{2066}';
const RLI: char = '\u{2067}';
const FSI: char = '\u{2068}';
const PDI: char = '\u{2069}';

fn s(cs: &[char]) -> String {
    cs.iter().collect()
}

#[test]
fn balanced_isolates_without_separators_are_inline_safe() {
    assert!(inline_safe(""));
    assert!(inline_safe("ab \u{0628}"));
    assert!(inline_safe(&s(&[FSI, 'a', PDI])));
    assert!(inline_safe(&s(&[LRI, RLI, PDI, PDI])));
    // Embeddings and overrides do not count: X6a closes them.
    assert!(inline_safe("\u{202B}\u{202E}a"));
    assert!(inline_safe("\u{202C}"));
    // U+2028 is Bidi_Class WS, not B.
    assert!(inline_safe("a\u{2028}b"));
}

#[test]
fn unbalanced_isolates_are_not_inline_safe() {
    assert!(!inline_safe(&s(&[PDI])));
    assert!(!inline_safe(&s(&[RLI])));
    assert!(!inline_safe(&s(&['\u{05D1}', PDI])));
    // Sum zero, but a prefix goes negative.
    assert!(!inline_safe(&s(&[PDI, FSI])));
    assert!(!inline_safe(&s(&[LRI, PDI, PDI, LRI])));
}

#[test]
fn every_paragraph_separator_breaks_inline_safety() {
    for b in [
        '\u{000A}', '\u{000D}', '\u{001C}', '\u{001D}', '\u{001E}', '\u{0085}', '\u{2029}',
    ] {
        assert!(!inline_safe(&format!("a{b}a")), "U+{:04X}", b as u32);
    }
}

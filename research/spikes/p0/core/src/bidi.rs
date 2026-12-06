//! A1-r5, Def. 4.3: isolate balance and paragraph separators.

/// Bidi_Class = B (has_B in Def. 4.3).
pub const PARAGRAPH_SEPARATORS: [char; 7] = [
    '\u{000A}', '\u{000D}', '\u{001C}', '\u{001D}', '\u{001E}', '\u{0085}', '\u{2029}',
];

fn delta(c: char) -> i64 {
    match c {
        '\u{2066}' | '\u{2067}' | '\u{2068}' => 1,
        '\u{2069}' => -1,
        _ => 0,
    }
}

/// inline_safe(x) :⇔ isolate_balanced(x) ∧ ¬has_B(x).
pub fn inline_safe(x: &str) -> bool {
    let mut depth = 0i64;
    for c in x.chars() {
        if PARAGRAPH_SEPARATORS.contains(&c) {
            return false;
        }
        depth += delta(c);
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

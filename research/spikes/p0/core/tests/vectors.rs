//! Criterion 1: the round-trip set covers the characters and lengths the
//! criterion lists, and every vector survives decode(encode(v)) = v (C1).

use spike_core::codec::{decode_entry, decode_quote, encode_entry, encode_quote};
use spike_core::vectors::{entries, quotes};

fn all_texts() -> Vec<String> {
    let mut t: Vec<String> = Vec::new();
    for e in entries() {
        t.extend([e.txt, e.cl, e.cr]);
    }
    t.extend(quotes().into_iter().map(|q| q.txt));
    t
}

#[test]
fn set_contains_every_character_class_of_criterion_1() {
    let texts = all_texts();
    let has = |c: char| texts.iter().any(|t| t.contains(c));
    let required = [
        '\u{064E}', '\u{0650}', '\u{0651}', '\u{0652}', '\u{064B}', '\u{0670}', // harakat
        '\u{202A}', '\u{202B}', '\u{202C}', '\u{202D}', '\u{202E}', // embeddings, overrides
        '\u{2066}', '\u{2067}', '\u{2068}', '\u{2069}', // isolates
        '\u{200E}', '\u{200F}', '\u{061C}', // marks
        '\u{FEFF}', '\u{200D}', '\u{200C}', // BOM, ZWJ, ZWNJ
    ];
    for c in required {
        assert!(has(c), "missing U+{:04X}", c as u32);
    }
    assert!(
        texts.iter().any(|t| t.starts_with('\u{FEFF}')),
        "BOM at text start"
    );
    assert!(
        texts.iter().any(|t| t.chars().any(|c| c as u32 > 0xFFFF)),
        "non-BMP"
    );
    assert!(has('\u{10FFFF}') && has('\u{10000}'), "non-BMP bounds");
}

#[test]
fn set_contains_boundary_lengths() {
    let lens: Vec<usize> = all_texts().iter().map(String::len).collect();
    for n in [0, 1, 255, 256, 65535, 65536] {
        assert!(lens.contains(&n), "no text of {n} UTF-8 bytes");
    }
}

#[test]
fn set_contains_boundary_numbers() {
    let nums: Vec<u64> = entries()
        .iter()
        .flat_map(|e| [e.base].into_iter().chain(e.rlen).chain(e.att.clone()))
        .chain(
            quotes()
                .iter()
                .flat_map(|q| [q.pid, q.off, q.len, q.aoff, q.vu]),
        )
        .collect();
    for n in [0, (1 << 53) - 1, 1 << 53, (1 << 53) + 1, u64::MAX] {
        assert!(nums.contains(&n), "no number {n}");
    }
    assert!(entries().iter().any(|e| e.rlen.is_none()));
}

#[test]
fn every_vector_round_trips() {
    for e in entries() {
        let b = encode_entry(&e);
        assert_eq!(decode_entry(&b).as_ref(), Ok(&e));
    }
    for q in quotes() {
        let b = encode_quote(&q);
        assert_eq!(decode_quote(&b).as_ref(), Ok(&q));
    }
}

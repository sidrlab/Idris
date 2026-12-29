// SPDX-License-Identifier: MPL-2.0
//! The passage from UTF-8 to scalars and back, against the table of CODEC.md.

use idris_codec::{read_text, write_text};

/// The row of the table "UTF-8" of CODEC for the scalar `c`.
fn utf8(c: u32) -> Vec<u8> {
    let tail = |shift: u32| 0x80 + (c >> shift) % 64;
    let bytes = match c {
        0..0x80 => vec![c],
        0x80..0x800 => vec![0xC0 + (c >> 6), tail(0)],
        0x800..0x1_0000 => vec![0xE0 + (c >> 12), tail(6), tail(0)],
        _ => vec![0xF0 + (c >> 18), tail(12), tail(6), tail(0)],
    };
    bytes.into_iter().map(|b| b as u8).collect()
}

/// `valid` of A1-r5 §2 for one number.
fn is_scalar(c: u32) -> bool {
    c < 0x11_0000 && !(0xD800..0xE000).contains(&c)
}

/// All numbers up to past the last scalar: the surrogates and what is beyond have
/// bytes by the table too, and these are refused.
#[test]
fn every_scalar_has_the_bytes_of_the_table() {
    for c in 0..0x11_1000 {
        let bytes = utf8(c);
        let read = read_text(&bytes);
        if is_scalar(c) {
            let x = [char::from_u32(c).unwrap()];
            assert_eq!(write_text(&x), bytes, "{c:x}");
            assert_eq!(read.as_deref(), Some(&x[..]), "{c:x}");
        } else {
            assert_eq!(read, None, "{c:x}");
        }
    }
}

/// What is read has these bytes by the table, so that none was skipped, replaced or
/// read in a longer form than its own.
#[track_caller]
fn assert_exact(b: &[u8]) {
    if let Some(x) = read_text(b) {
        let bytes: Vec<u8> = x.iter().flat_map(|c| utf8(*c as u32)).collect();
        assert_eq!(bytes, b, "{b:02x?}");
        assert_eq!(write_text(&x), b, "{b:02x?}");
    }
}

/// All strings of one and two bytes; of three and four, all with any first two bytes
/// and the last ones at the edges of the continuation bytes.
#[test]
fn short_strings_are_read_exactly() {
    let edges = [0x00, 0x7F, 0x80, 0xBF, 0xC0];
    for a in 0..=u8::MAX {
        assert_exact(&[a]);
        for b in 0..=u8::MAX {
            assert_exact(&[a, b]);
            for c in edges {
                assert_exact(&[a, b, c]);
                for d in edges {
                    assert_exact(&[a, b, c, d]);
                }
            }
        }
    }
}

#[test]
fn wrong_strings_are_refused() {
    let wrong: [&[u8]; 12] = [
        // A lone continuation byte, bytes that never occur.
        &[0x80],
        &[0xFE],
        &[0xFF],
        // Longer forms of U+0000, U+007F, U+07FF, U+FFFF.
        &[0xC0, 0x80],
        &[0xC1, 0xBF],
        &[0xE0, 0x9F, 0xBF],
        &[0xF0, 0x8F, 0xBF, 0xBF],
        // Surrogates, alone and as a pair.
        &[0xED, 0xA0, 0x80],
        &[0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80],
        // U+110000.
        &[0xF4, 0x90, 0x80, 0x80],
        // A scalar cut short, at the end and before another.
        &[0xD9],
        &[0xD9, 0x41],
    ];
    for b in wrong {
        assert_eq!(read_text(b), None, "{b:02x?}");
        // Right text around it does not help.
        let inside = [&[0x41], b, &[0x41]].concat();
        assert_eq!(read_text(&inside), None, "{b:02x?}");
    }
}

// SPDX-License-Identifier: MPL-2.0
//! The passage between the UTF-8 bytes of a text and its array of scalars. It
//! is an obligation of the codec, which does not exist yet: `decode` below
//! states what the codec has to do, and the tests check that a slice of the
//! scalars is then exactly the bytes [b(off), b(off + len)) of the source,
//! b(k) being the length in bytes of the first k scalars.

use idris_evidence_core::gate_parts::slice;

/// Strict UTF-8 (RFC 3629): no replacement, normalization or omission.
fn decode(bytes: &[u8]) -> Option<Vec<char>> {
    Some(std::str::from_utf8(bytes).ok()?.chars().collect())
}

fn encode(x: &[char]) -> Vec<u8> {
    x.iter().collect::<String>().into_bytes()
}

/// b(0), …, b(N), read from the bytes alone: a scalar starts at every byte
/// that is not a continuation byte 10xxxxxx.
fn byte_offsets(bytes: &[u8]) -> Vec<usize> {
    let starts = (0..bytes.len()).filter(|&i| bytes[i] & 0xC0 != 0x80);
    starts.chain([bytes.len()]).collect()
}

#[track_caller]
fn assert_slice_is_the_source_bytes(bytes: &[u8], x: &[char], b: &[usize], off: usize, len: usize) {
    let y = slice(x, off as u64, len as u64).expect("the span is within the text");
    assert_eq!(encode(y), bytes[b[off]..b[off + len]], "({off}, {len})");
}

#[test]
fn scalars_at_the_edges_of_every_byte_length() {
    // RFC 3629 §3, and the scalars around the surrogates.
    let vectors: [(&[u8], u32); 10] = [
        (&[0x00], 0x0000),
        (&[0x7F], 0x007F),
        (&[0xC2, 0x80], 0x0080),
        (&[0xDF, 0xBF], 0x07FF),
        (&[0xE0, 0xA0, 0x80], 0x0800),
        (&[0xED, 0x9F, 0xBF], 0xD7FF),
        (&[0xEE, 0x80, 0x80], 0xE000),
        (&[0xEF, 0xBF, 0xBF], 0xFFFF),
        (&[0xF0, 0x90, 0x80, 0x80], 0x1_0000),
        (&[0xF4, 0x8F, 0xBF, 0xBF], 0x10_FFFF),
    ];
    for (bytes, scalar) in vectors {
        let x = decode(bytes).expect("valid UTF-8");
        assert_eq!(x.iter().map(|c| *c as u32).collect::<Vec<_>>(), [scalar]);
        assert_eq!(encode(&x), bytes);
    }
}

#[test]
fn malformed_bytes_are_refused_and_not_replaced() {
    let malformed: [&[u8]; 10] = [
        &[0x80],                   // a continuation byte alone
        &[0xD8],                   // cut after the first byte
        &[0xF0, 0x9F, 0x98],       // cut before the last byte
        &[0xC0, 0x80],             // overlong U+0000
        &[0xE0, 0x80, 0xAF],       // overlong U+002F
        &[0xF0, 0x82, 0x82, 0xAC], // overlong U+20AC
        &[0xED, 0xA0, 0x80],       // surrogate U+D800
        &[0xED, 0xBF, 0xBF],       // surrogate U+DFFF
        &[0xF4, 0x90, 0x80, 0x80], // above U+10FFFF
        &[0xFF],
    ];
    for bytes in malformed {
        assert_eq!(decode(bytes), None, "{bytes:02X?}");
        let within = [b"A", bytes, b"B"].concat();
        assert_eq!(decode(&within), None, "{within:02X?}");
    }
}

#[test]
fn text_is_neither_normalized_nor_trimmed() {
    // Composed and decomposed é, a byte order mark, CR LF, a joiner.
    let kept: [(&str, &[char]); 5] = [
        ("\u{E9}", &['\u{E9}']),
        ("e\u{301}", &['e', '\u{301}']),
        ("\u{FEFF}A", &['\u{FEFF}', 'A']),
        ("A\r\n", &['A', '\r', '\n']),
        ("\u{644}\u{200D}", &['\u{644}', '\u{200D}']),
    ];
    for (source, scalars) in kept {
        assert_eq!(decode(source.as_bytes()).as_deref(), Some(scalars));
    }
}

#[test]
fn every_slice_of_a_mixed_text_is_its_source_bytes() {
    // é A B, beh with fatha, €, 😀: 2, 1, 1, 2, 2, 3 and 4 bytes.
    let bytes = "\u{E9}AB\u{628}\u{64E}\u{20AC}\u{1F600}".as_bytes();
    let b = byte_offsets(bytes);
    assert_eq!(b, [0, 2, 3, 4, 6, 8, 11, 15]);
    let x = decode(bytes).expect("valid UTF-8");
    assert_eq!(x.len(), 7);
    for off in 0..=7 {
        for len in 0..=7 - off {
            assert_slice_is_the_source_bytes(bytes, &x, &b, off, len);
        }
    }
}

#[test]
fn slices_of_the_p1_source_are_its_bytes() {
    let bytes =
        include_bytes!("../../../fixtures/source/islamhouse-2832482/transcription/text.txt");
    let b = byte_offsets(bytes);
    let x = decode(bytes).expect("valid UTF-8");
    let n = b.len() - 1;
    assert_eq!(x.len(), n);
    assert!(n < bytes.len(), "the text is not ASCII");
    for off in 0..n {
        for len in [1, 2, 40] {
            assert_slice_is_the_source_bytes(bytes, &x, &b, off, len.min(n - off));
        }
    }
    assert_slice_is_the_source_bytes(bytes, &x, &b, 0, n);
}

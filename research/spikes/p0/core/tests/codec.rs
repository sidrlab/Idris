//! Criterion 1, seam 1a: canonical encoding of Entry and QuoteOut (A1-r5 §15).
//! Expected bytes are written out by hand from the §15 table, not by the codec.

use spike_core::codec::{
    DecodeError, Entry, PageSt, Quote, SCHEMA, decode_entry, decode_quote, encode_entry,
    encode_quote,
};

fn hex(s: &str) -> Vec<u8> {
    let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn minimal_entry() -> Entry {
    Entry {
        rev: [0x11; 32],
        rlen: Some(3),
        obj: [0x22; 32],
        base: 0,
        txt: "\u{0628}\u{064E}".to_string(), // بَ
        cl: String::new(),
        cr: String::new(),
        att: vec![],
        orig: [0x33; 32],
    }
}

#[test]
fn schema_of_the_spike_is_one() {
    assert_eq!(SCHEMA, 1);
}

fn minimal_entry_bytes() -> Vec<u8> {
    hex(&[
        "000000000000000e",             // u64 length of the DS tag
        "69647269733a65303a656e747279", // "idris:e0:entry"
        "0000000000000001",             // schema
        &"11".repeat(32),               // rev
        "01 0000000000000003",          // rlen = Some 3
        &"22".repeat(32),               // obj
        "0000000000000000",             // base
        "0000000000000004 d8a8d98e",    // txt: 4 UTF-8 bytes of U+0628 U+064E
        "0000000000000000",             // cl
        "0000000000000000",             // cr
        "0000000000000000",             // att: empty list
        &"33".repeat(32),               // orig
    ]
    .concat())
}

#[test]
fn entry_is_encoded_as_obj_entry_without_id() {
    let expected = minimal_entry_bytes();
    assert_eq!(expected.len(), 179);
    assert_eq!(encode_entry(&minimal_entry()), expected);
}

fn verified_quote() -> Quote {
    Quote {
        pid: 7,
        txt: "a".to_string(),
        ev: [0x44; 32],
        off: 2,
        len: 1,
        rev: [0x11; 32],
        obj: [0x22; 32],
        orig: [0x33; 32],
        aoff: 5,
        kid: [0x55; 32],
        ppid: [0x66; 32],
        page: PageSt::Verified {
            fac: [0x77; 32],
            pages: vec![9],
            anchors: vec![[0x88; 32]],
        },
        vu: 1000,
    }
}

fn verified_quote_bytes() -> Vec<u8> {
    hex(&[
        "000000000000000e",
        "69647269733a65303a71756f7465",      // "idris:e0:quote"
        "0000000000000001",                  // schema
        "0000000000000007",                  // pid
        "0000000000000001 61",               // txt "a"
        &"44".repeat(32),                    // ev
        "0000000000000002",                  // off
        "0000000000000001",                  // len
        &"11".repeat(32),                    // rev
        &"22".repeat(32),                    // obj
        &"33".repeat(32),                    // orig
        "0000000000000005",                  // aoff
        &"55".repeat(32),                    // kid
        &"66".repeat(32),                    // ppid
        "01",                                // PageSt::Verified (NoClaim 0, Verified 1, TextOnly 2)
        &"77".repeat(32),                    // fac
        "0000000000000001 0000000000000009", // pages = [9]
        "0000000000000001",                  // anchors: one element
        &"88".repeat(32),
        "00000000000003e8", // vu = 1000
    ]
    .concat())
}

#[test]
fn quote_is_encoded_as_obj_quote_with_page_constructor_byte() {
    let expected = verified_quote_bytes();
    assert_eq!(expected.len(), 360);
    assert_eq!(encode_quote(&verified_quote()), expected);
}

#[test]
fn page_constructors_noclaim_and_textonly() {
    let mut q = verified_quote();
    q.page = PageSt::NoClaim;
    let b = encode_quote(&q);
    assert_eq!(&b[b.len() - 9..], &hex("00 00000000000003e8")[..]);
    q.page = PageSt::TextOnly { fac: [0x77; 32] };
    let b = encode_quote(&q);
    assert_eq!(
        &b[b.len() - 41..b.len() - 8],
        &hex(&["02", &"77".repeat(32)].concat())[..]
    );
}

#[test]
fn hand_written_bytes_decode_to_the_values() {
    assert_eq!(decode_entry(&minimal_entry_bytes()), Ok(minimal_entry()));
    assert_eq!(decode_quote(&verified_quote_bytes()), Ok(verified_quote()));
}

/// Replace `len` bytes at `at` in the minimal Entry literal.
fn patched_entry(at: usize, new: &str) -> Vec<u8> {
    let mut b = minimal_entry_bytes();
    let new = hex(new);
    b.splice(at..at + new.len(), new);
    b
}

// Offsets in the minimal Entry literal: tag 0..22, schema 22..30, rev 30..62,
// rlen 62..71, obj 71..103, base 103..111, txt length 111..119, txt 119..123,
// cl 123..131, cr 131..139, att count 139..147, orig 147..179.

#[test]
fn decoder_rejects_non_canonical_and_foreign_bytes() {
    let mut trailing = minimal_entry_bytes();
    trailing.push(0);
    assert_eq!(decode_entry(&trailing), Err(DecodeError::Trailing));

    let truncated = &minimal_entry_bytes()[..178];
    assert_eq!(decode_entry(truncated), Err(DecodeError::Truncated));

    // Domain tag of a quote is not an entry.
    assert_eq!(decode_entry(&verified_quote_bytes()), Err(DecodeError::Tag));
    assert_eq!(
        decode_entry(&patched_entry(29, "02")),
        Err(DecodeError::Schema)
    );

    // Option byte other than 0x00 / 0x01.
    assert_eq!(
        decode_entry(&patched_entry(62, "02")),
        Err(DecodeError::Tag)
    );

    // UTF-8 (RFC 3629): overlong "/" (C0 AF), encoded surrogate U+D800 (ED A0 80).
    // The decoder fails on the text field, before the bytes that follow it.
    let overlong = patched_entry(111, "0000000000000002 c0af");
    assert_eq!(decode_entry(&overlong), Err(DecodeError::Utf8));
    let surrogate = patched_entry(111, "0000000000000003 eda080");
    assert_eq!(decode_entry(&surrogate), Err(DecodeError::Utf8));

    // Length prefix far beyond the input must not allocate or panic.
    assert_eq!(
        decode_entry(&patched_entry(111, "ffffffffffffffff")),
        Err(DecodeError::Truncated)
    );
    assert_eq!(
        decode_entry(&patched_entry(139, "0000010000000000")),
        Err(DecodeError::Truncated)
    );
}

#[test]
fn decoder_rejects_unknown_page_constructor() {
    let mut b = verified_quote_bytes();
    let at = b.len() - (8 + 32 + 8 + 8 + 8 + 32 + 1);
    assert_eq!(b[at], 0x01);
    b[at] = 0x03;
    assert_eq!(decode_quote(&b), Err(DecodeError::Tag));
}

#[test]
fn digest_is_sha256() {
    // FIPS 180-2, Appendix B.1: SHA-256("abc").
    assert_eq!(
        spike_core::codec::digest(b"abc").to_vec(),
        hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    );
}

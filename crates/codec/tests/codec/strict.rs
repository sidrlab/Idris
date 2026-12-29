// SPDX-License-Identifier: MPL-2.0
//! Reading refuses what is not written: every byte of every reference string replaced
//! by every other one, every truncation, every byte after the end, every string under
//! another reader, and lengths that the input does not have.

use idris_codec::{SkeletonRead, read_skeleton};

use crate::laws::{self, Rewrite};
use crate::reference;

/// The names in `bytes.txt` that begin so, with the reader for them.
const READERS: [(&[&str], Rewrite); 6] = [
    (&["entry", "limit-entry"], laws::entry),
    (&["anchor", "limit-anchor"], laws::anchor),
    (&["policy", "limit-policy"], laws::policy),
    (&["origin", "limit-origin"], laws::origin),
    (&["skeleton-object"], laws::stored_skeleton),
    (
        &["skeleton", "skeleton-empty", "limit-skeleton"],
        laws::skeleton,
    ),
];

/// The reference strings of a reader.
fn strings(reader: usize) -> Vec<(&'static str, Vec<u8>)> {
    let (starts, _) = READERS[reader];
    let of = |name: &str| match reader {
        5 => starts.contains(&name),
        _ => starts.iter().any(|start| name.starts_with(start)),
    };
    let lines = reference().into_iter();
    lines
        .filter(|(name, _)| of(name))
        .map(|(name, line)| (name, line.bytes))
        .collect()
}

/// All replacements in the strings of a reader: some are read, others refused.
fn replace_every_byte(reader: usize) {
    let (_, rewrite) = READERS[reader];
    for (name, mut b) in strings(reader) {
        let (mut read, mut refused) = (0, 0);
        for i in 0..b.len() {
            let original = b[i];
            for byte in (0..=u8::MAX).filter(|byte| *byte != original) {
                b[i] = byte;
                match rewrite(&b) {
                    Some(written) => {
                        assert_eq!(written, b, "{name}: {byte:02x} at {i}");
                        read += 1;
                    }
                    None => refused += 1,
                }
            }
            b[i] = original;
        }
        assert!(
            read > 0 && refused > 0,
            "{name}: {read} read, {refused} refused"
        );
    }
}

// A test for each reader, so that they run at the same time.
#[test]
fn another_byte_in_an_entry() {
    replace_every_byte(0);
}

#[test]
fn another_byte_in_an_anchor() {
    replace_every_byte(1);
}

#[test]
fn another_byte_in_a_policy() {
    replace_every_byte(2);
}

#[test]
fn another_byte_in_an_origin() {
    replace_every_byte(3);
}

#[test]
fn another_byte_in_a_stored_skeleton() {
    replace_every_byte(4);
}

#[test]
fn another_byte_in_a_skeleton() {
    replace_every_byte(5);
}

#[test]
fn a_string_cut_short_or_continued_is_refused() {
    for (reader, (_, rewrite)) in READERS.iter().enumerate() {
        for (name, b) in strings(reader) {
            assert!(rewrite(&b).is_some(), "{name}");
            for end in 0..b.len() {
                assert_eq!(rewrite(&b[..end]), None, "{name} up to {end}");
            }
            for byte in 0..=u8::MAX {
                let longer = [&b[..], &[byte]].concat();
                assert_eq!(rewrite(&longer), None, "{name} and {byte:02x}");
            }
            assert_eq!(rewrite(&b.repeat(2)), None, "{name} twice");
        }
    }
}

#[test]
fn a_reader_refuses_the_strings_of_every_other_type() {
    for (reader, (_, rewrite)) in READERS.iter().enumerate() {
        let own = strings(reader);
        for (name, line) in reference() {
            let expected = own.iter().any(|(n, _)| *n == name);
            assert_eq!(rewrite(&line.bytes).is_some(), expected, "{name}");
        }
    }
}

/// The label is compared whole: here its length and its bytes change together, so what
/// follows it is read at its own place.
#[test]
fn a_part_of_a_label_or_a_longer_one_is_refused() {
    // The skeleton itself, the last reader, has no label.
    for (reader, (_, rewrite)) in READERS.iter().enumerate().take(5) {
        for (name, b) in strings(reader) {
            let (label, rest) = b[8..].split_at(usize::from(b[7]));
            let with = |label: &[u8]| {
                let length = (label.len() as u64).to_be_bytes();
                rewrite(&[&length[..], label, rest].concat())
            };
            assert_eq!(with(label), Some(b.clone()), "{name}");
            for end in 0..label.len() {
                assert_eq!(
                    with(&label[..end]),
                    None,
                    "{name}: {end} bytes of the label"
                );
            }
            for more in [&b"2"[..], &[0], label] {
                assert_eq!(with(&[label, more].concat()), None, "{name} and {more:?}");
            }
        }
    }
}

/// The number of a list and the length of a string of bytes are only declared. With
/// memory reserved for them these would fail with "capacity overflow", or want
/// terabytes.
#[test]
fn a_declared_length_costs_no_memory() {
    for (reader, (_, rewrite)) in READERS.iter().enumerate() {
        for (name, b) in strings(reader) {
            for i in 0..=b.len() - 8 {
                for length in [u64::MAX, 1 << 63, 1 << 60, 1 << 45] {
                    let mut b = b.clone();
                    b[i..i + 8].copy_from_slice(&length.to_be_bytes());
                    if let Some(written) = rewrite(&b) {
                        assert_eq!(written, b, "{name}: {length} at {i}");
                    }
                }
            }
        }
    }
}

/// sk₁ of A1-r5 §13.5, a quote and its translation, with every byte replaced. The
/// places of its fields are those of the table in CODEC, "Элемент skeleton".
#[test]
fn another_byte_in_a_skeleton_with_a_translation() {
    let sb = reference().remove("skeleton-translation").unwrap().bytes;
    assert_eq!(sb.len(), 121);
    for i in 0..sb.len() {
        for byte in (0..=u8::MAX).filter(|byte| *byte != sb[i]) {
            let mut b = sb.clone();
            b[i] = byte;
            let answer = match read_skeleton(&b) {
                SkeletonRead::Malformed => "malformed",
                SkeletonRead::Translation => "translation",
                SkeletonRead::Decoded(_) => "decoded",
            };
            let expected = match i {
                // uid; the number of the quote, ev, off, len; the number of the
                // translation, qref.
                0..8 | 24..32 | 40..88 | 97..105 | 113..121 => "translation",
                // The tag of the quote: 1 makes it a translation with a body of 49
                // bytes, any other an unknown item beside the translation.
                23 if byte == 1 => "malformed",
                16..24 => "translation",
                // The tag of the translation: 0 makes it a quote with a body of 8
                // bytes, any other an unknown item.
                96 if byte == 0 => "malformed",
                89..97 => "decoded",
                // The number of items, the lengths of the bodies, preq.
                8..16 | 32..40 | 88 | 105..113 => "malformed",
                _ => unreachable!(),
            };
            assert_eq!(answer, expected, "{byte:02x} at {i}");
        }
    }
}

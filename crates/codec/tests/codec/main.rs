// SPDX-License-Identifier: MPL-2.0
//! The codec against the bytes of `../reference/bytes.txt`, which come from the
//! accepted model and from the tables of CODEC.md, against the examples of
//! docs/specs/codec-examples.md and docs/specs/signer-examples.md and against the laws
//! C1 and C2. No expected value is taken from the crate itself.

#![expect(
    clippy::cast_possible_truncation,
    reason = "a byte is taken out of a random number, a scalar or a small index"
)]

mod examples;
mod laws;
mod limits;
mod order;
mod random;
mod reference;
mod signer_examples;
mod strict;
mod text;
mod values;

use std::collections::BTreeMap;

use idris_codec::Object;
use idris_core::Digest;

/// The bytes of a line of `bytes.txt`, and the address if it is an object.
struct Line {
    address: Option<Digest>,
    bytes: Vec<u8>,
}

fn reference() -> BTreeMap<&'static str, Line> {
    include_str!("../reference/bytes.txt")
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let [name, address, bytes] = line.split(' ').collect::<Vec<_>>()[..] else {
                panic!("{line}");
            };
            let address = (address != "-").then(|| Digest(hex(address).try_into().unwrap()));
            let bytes = hex(bytes);
            (name, Line { address, bytes })
        })
        .collect()
}

fn hex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2), "{s}");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// The digest that is the number `n`, `mkId n` in values.v.
fn digest(n: u64) -> Digest {
    let mut bytes = [0; 32];
    bytes[24..].copy_from_slice(&n.to_be_bytes());
    Digest(bytes)
}

fn text(s: &str) -> Vec<char> {
    s.chars().collect()
}

/// The object has the length `length`, and its address begins with `start`.
#[track_caller]
fn assert_object(object: &Object, length: usize, start: &str) {
    assert_eq!(object.bytes.len(), length);
    assert_starts(object.address, start);
}

#[track_caller]
fn assert_starts(address: Digest, start: &str) {
    assert_eq!(address.0[..4], hex(start), "{address:02x?}");
}

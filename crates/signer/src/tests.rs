// SPDX-License-Identifier: MPL-2.0
//! Tests of the parts that the crate does not export.

mod assemble;
mod examples;
mod seed;

use idris_core::*;
use idris_evidence_core::*;

/// The seeds of the first two vectors of RFC 8032, section 7.1.
const SEEDS: [&str; 2] = [
    "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
    "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
];

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// The digest `n` of docs/specs/signer-examples.md: 32 bytes, the last of which is `n`.
fn digest(n: u8) -> Digest {
    let mut d = [0; 32];
    d[31] = n;
    Digest(d)
}

/// The entry with the word of the examples.
fn word() -> Entry {
    addressed(Entry {
        id: EvId(digest(0)),
        rev: RevId(digest(2)),
        rlen: Some(3),
        obj: ObjId(digest(4)),
        base: 0,
        txt: "قلم".chars().collect(),
        cl: vec![],
        cr: vec![],
        att: vec![],
        orig: OriginId(digest(5)),
    })
}

/// `e` with its own address.
fn addressed(e: Entry) -> Entry {
    idris_codec::read_entry(&idris_codec::write_entry(&e).bytes).unwrap()
}

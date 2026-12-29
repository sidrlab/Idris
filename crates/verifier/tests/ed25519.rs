// SPDX-License-Identifier: Apache-2.0
//! The key and the rule of the signature against the edge cases of `ed25519/vectors.txt`.
//! The answers there are computed from the rule by vectors.py, not by a library.

use idris_verifier::{Context, Expected, Refusal, ReleaseKey, verify};

struct Vector {
    name: &'static str,
    answer: &'static str,
    key: [u8; 32],
    message: Vec<u8>,
    signature: Vec<u8>,
}

fn vectors() -> Vec<Vector> {
    include_str!("ed25519/vectors.txt")
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let [name, answer, key, message, signature] = line.split(' ').collect::<Vec<_>>()[..]
            else {
                panic!("{line}");
            };
            Vector {
                name,
                answer,
                key: hex(key).try_into().unwrap(),
                message: hex(message),
                signature: hex(signature),
            }
        })
        .collect()
}

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    assert!(s.len().is_multiple_of(2), "{s}");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// Whether the signature is accepted. The messages are no units, so a signature that is
/// accepted gives `Format`, the next check.
fn accepted(message: &[u8], signature: &[u8; 64], key: &ReleaseKey) -> bool {
    let expected = Expected {
        context: Context {
            subj: 0,
            ter: 0,
            pur: 0,
            loc: 0,
            sel: None,
        },
        rqid: [0; 32],
        dreq: [0; 32],
        ppid: [0; 32],
    };
    match verify(message, signature, key, &expected, 0) {
        Err(Refusal::Signature) => false,
        Err(Refusal::Format) => true,
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_key_is_the_canonical_encoding_of_a_point_not_of_small_order() {
    let mut refused = 0;
    for v in vectors() {
        let key = ReleaseKey::from_bytes(&v.key);
        assert_eq!(key.is_none(), v.answer == "key", "{}", v.name);
        refused += usize::from(key.is_none());
    }
    assert_eq!(refused, 50);
}

/// The library alone takes some of the keys `key-p+*`, and not as weak ones: without a
/// check of our own one key would have two encodings and two key_id.
#[test]
fn the_library_takes_keys_that_are_not_canonical() {
    let taken = |v: &Vector| {
        ed25519_dalek::VerifyingKey::from_bytes(&v.key).is_ok_and(|key| !key.is_weak())
    };
    let ours = vectors()
        .into_iter()
        .filter(|v| v.name.starts_with("key-p+"));
    assert!(ours.filter(taken).count() > 0);
}

#[test]
fn a_signature_is_accepted_by_the_strict_rule_only() {
    let mut answers = [0, 0];
    for v in vectors().iter().filter(|v| v.answer != "key") {
        let key = ReleaseKey::from_bytes(&v.key).unwrap();
        // One of another length has no representation in `verify`.
        let signature = <&[u8; 64]>::try_from(&v.signature[..]);
        assert_eq!(signature.is_err(), v.answer == "length", "{}", v.name);
        if let Ok(signature) = signature {
            let accepted = accepted(&v.message, signature, &key);
            assert_eq!(accepted, v.answer == "accept", "{}", v.name);
            answers[usize::from(accepted)] += 1;
        }
    }
    assert_eq!(answers, [14 + 19 + 26, 139]);
}

/// The first 8 bytes of the key_id, the subjects of docs/specs/signer-examples.md, for the
/// public keys of the first two vectors of RFC 8032, section 7.1.
#[test]
fn the_id_of_a_key_is_the_address_of_its_object() {
    for (key, start) in [
        (
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
            0x4c01_9358_128d_8476_u64,
        ),
        (
            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
            0x29e5_4d9b_4550_e3d6,
        ),
    ] {
        let key = ReleaseKey::from_bytes(&hex(key).try_into().unwrap()).unwrap();
        assert_eq!(key.id()[..8], start.to_be_bytes());
    }
}

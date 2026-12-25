// SPDX-License-Identifier: MPL-2.0
//! QS1, QS2 and the text of QS7 together, as admitQ calls them (contract
//! docs/specs/evidence-core.md): lookup, quote_end for the text found, slice
//! of the same text.

use idris_core::{Digest, EvId, ObjId, OriginId, RevId};
use idris_evidence_core::{Entry, Manifest, lookup, quote_end, slice};

#[derive(PartialEq, Eq, Debug)]
enum Outcome {
    Quote(Vec<char>),
    MissingEntry,
    BadSpan,
}

fn quote(ev: EvId, off: u64, len: u64, m: &Manifest) -> Outcome {
    let Some(e) = lookup(ev, m) else {
        return Outcome::MissingEntry;
    };
    if quote_end(off, len, e.txt.len()).is_none() {
        return Outcome::BadSpan;
    }
    let text = slice(&e.txt, off, len).expect("QS2 accepted the span");
    Outcome::Quote(text.to_vec())
}

/// The address with this number, big-endian.
fn address(n: u64) -> EvId {
    let mut bytes = [0; 32];
    bytes[24..].copy_from_slice(&n.to_be_bytes());
    EvId(Digest(bytes))
}

fn manifest(texts: Vec<(u64, Vec<char>)>) -> Manifest {
    let one = Digest([1; 32]);
    let entry = |(id, txt)| Entry {
        id: address(id),
        rev: RevId(one),
        rlen: None,
        obj: ObjId(one),
        base: 3,
        txt,
        cl: vec![],
        cr: vec![],
        att: vec![],
        orig: OriginId(one),
    };
    Manifest {
        schema: 1,
        entries: texts.into_iter().map(entry).collect(),
        anchors: vec![],
    }
}

#[test]
fn every_accepted_span_of_a_small_text_has_its_exact_slice() {
    let all = ['é', 'ب', '\u{064E}', '😀'];
    let mut accepted = 0;
    for n in 0..=all.len() {
        let x = &all[..n];
        for off in 0..=6 {
            for len in 0..=6 {
                let y = slice(x, off, len);
                let Some(end) = quote_end(off, len, n) else {
                    // Of the spans QS2 refuses only the empty ones have a slice.
                    assert!(y.is_none() || len == 0, "({off}, {len}) of {n}");
                    continue;
                };
                accepted += 1;
                let y = y.expect("QS2 accepted the span");
                assert_eq!(y.len() as u64, len);
                assert_eq!(off + len, end);
                for (i, scalar) in y.iter().enumerate() {
                    assert_eq!(*scalar, x[off as usize + i], "({off}, {len}) of {n}");
                }
            }
        }
    }
    // N(N + 1)/2 spans for N = 0, 1, 2, 3, 4.
    assert_eq!(accepted, 1 + 3 + 6 + 10);
}

#[test]
fn the_length_checked_is_that_of_the_text_found() {
    let m = manifest(vec![(1, vec!['A', 'B', 'C']), (2, vec!['D'])]);
    assert_eq!(quote(address(2), 0, 1, &m), Outcome::Quote(vec!['D']));
    assert_eq!(quote(address(2), 1, 1, &m), Outcome::BadSpan);
}

/// Every case of tests/model/admit_q.txt: the outcome that GateA.admitQ of the
/// accepted Rocq model computes (tests/model/generate.sh).
#[test]
fn outcomes_agree_with_the_model() {
    let scalars = |fields: &[&str]| -> Vec<char> {
        let scalar = |s: &&str| char::from_u32(s.parse().expect("a number")).expect("a scalar");
        fields.iter().map(scalar).collect()
    };
    let number = |s: &str| s.parse::<u64>().expect("a number");

    let mut texts = vec![];
    let mut cases = vec![];
    for line in include_str!("model/admit_q.txt").lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        match fields[..] {
            ["#", ..] => {}
            ["entry", id, ref txt @ ..] => texts.push((number(id), scalars(txt))),
            ["case", ev, off, len, ref outcome @ ..] => {
                let expected = match outcome {
                    ["quote", txt @ ..] => Outcome::Quote(scalars(txt)),
                    ["missing_entry"] => Outcome::MissingEntry,
                    ["bad_span"] => Outcome::BadSpan,
                    _ => panic!("unknown outcome: {line}"),
                };
                cases.push((number(ev), number(off), number(len), expected));
            }
            _ => panic!("unknown line: {line}"),
        }
    }
    let m = manifest(texts);

    let (mut quotes, mut missing, mut bad) = (0, 0, 0);
    for (ev, off, len, expected) in &cases {
        assert_eq!(
            quote(address(*ev), *off, *len, &m),
            *expected,
            "address {ev}, span ({off}, {len})"
        );
        match expected {
            Outcome::Quote(_) => quotes += 1,
            Outcome::MissingEntry => missing += 1,
            Outcome::BadSpan => bad += 1,
        }
    }
    // 6 addresses with 36 spans each. Two are absent; the texts found have 3,
    // 4, 3 and 0 scalars, that is 6 + 10 + 6 + 0 quotable spans.
    assert_eq!((quotes, missing, bad), (22, 72, 122));
}

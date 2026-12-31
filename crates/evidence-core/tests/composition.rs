// SPDX-License-Identifier: MPL-2.0
//! QS1, QS2 and the text of QS7 in admitQ: lookup, quote_end for the text
//! found, slice of the same text. The other steps accept everything here, as
//! in tests/model/admit_q.v. The whole of admitQ is in tests/admit_q.

use idris_core::*;
use idris_evidence_core::gate_parts::*;
use idris_evidence_core::*;

#[derive(PartialEq, Eq, Debug)]
enum Outcome {
    Quote(Vec<char>),
    MissingEntry,
    BadSpan,
}

/// Every position is a boundary.
struct Everywhere;

impl Graphemes for Everywhere {
    fn boundary(&self, _: &[char], _: bool, _: bool, _: usize) -> Option<bool> {
        Some(true)
    }
}

/// admitQ with the policy and the context of tests/model/admit_q.v at 10.
fn quote(ev: EvId, off: u64, len: u64, m: &Manifest) -> Outcome {
    let one = address(1).0;
    let citation = Rule {
        rid: RuleId(1),
        eff: Effect::Allow,
        subj: Pat::Any,
        obj: Pat::Any,
        ter: Pat::Any,
        pur: Pat::Any,
        op: Op::Citation,
        prv: Pat::Any,
        basis: BasisId(1),
        from: Time(0),
        until: Time(100),
    };
    let pi = Policy {
        pid: PolicyId(one),
        iss: Time(0),
        delta: 100,
        rules: vec![citation],
        rvb: vec![],
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        auth: vec![],
    };
    let c = RequestContext {
        subj: SubjId(1),
        ter: TerrId(1),
        pur: PurpId(1),
        loc: Lang(1),
        sel: None,
    };
    let s = QuoteItem {
        pid: PropId(1),
        ev,
        off,
        len,
        preq: None,
    };
    match admit_q(&Everywhere, one, m, &pi, &c, Time(10), &s) {
        Ok(q) => Outcome::Quote(q.txt),
        Err(QuoteRefusal::MissingEntry) => Outcome::MissingEntry,
        Err(QuoteRefusal::BadSpan) => Outcome::BadSpan,
        Err(other) => panic!("only QS1 and QS2 can refuse here, not {other:?}"),
    }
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
                let start = usize::try_from(off).unwrap();
                for (i, scalar) in y.iter().enumerate() {
                    assert_eq!(*scalar, x[start + i], "({off}, {len}) of {n}");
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

// SPDX-License-Identifier: Apache-2.0
//! The checks of V4 on the signed units of `units/signed.txt`, first of all the examples
//! that the owner agreed on, docs/specs/signer-examples.md, "Что отвечает V4". The
//! signatures there are not of the library that the crate uses.

use idris_verifier::{
    Content, Context, Digest, Expected, Item, Page, Quote, QuoteReason, Refusal, ReleaseKey, Unit,
    UnitReason, verify,
};

/// The public keys of the first two vectors of RFC 8032, section 7.1, and their subjects.
const KEYS: [(&str, u64); 2] = [
    (
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        0x4c01_9358_128d_8476,
    ),
    (
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        0x29e5_4d9b_4550_e3d6,
    ),
];

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn line(name: &str) -> (Vec<u8>, &'static str) {
    let mut lines = include_str!("units/signed.txt").lines();
    let line = lines.find(|line| line.split(' ').next() == Some(name));
    let [_, first, second] = line.unwrap().split(' ').collect::<Vec<_>>()[..] else {
        panic!("{name}");
    };
    (hex(first), second)
}

fn signed(name: &str) -> (Vec<u8>, [u8; 64]) {
    let (su, signature) = line(name);
    (su, hex(signature).try_into().unwrap())
}

fn named(name: &str) -> Digest {
    line(name).0.try_into().unwrap()
}

fn digest(n: u8) -> Digest {
    let mut d = [0; 32];
    d[31] = n;
    d
}

fn key(i: usize) -> ReleaseKey {
    ReleaseKey::from_bytes(&hex(KEYS[i].0).try_into().unwrap()).unwrap()
}

/// The word on the device with the first key: the request 7, the policy 9.
fn expected() -> Expected {
    Expected {
        context: Context {
            subj: KEYS[0].1,
            ter: 0,
            pur: 0,
            // rus
            loc: 0x72_7573,
            sel: Some(digest(2)),
        },
        rqid: digest(7),
        dreq: named("dreq"),
        ppid: digest(9),
    }
}

fn quote(vu: u64) -> Quote<'static> {
    Quote {
        text: "قلم",
        ev: named("ev"),
        off: 0,
        len: 3,
        rev: digest(2),
        obj: digest(4),
        orig: digest(5),
        aoff: 0,
        page: Page::NoClaim,
        vu,
    }
}

fn released(contents: Vec<(u64, Content<'_>)>) -> Unit<'_> {
    let item = |(pid, content)| Item { pid, content };
    Unit::Released(contents.into_iter().map(item).collect())
}

/// The answer to the unit `name` under the first key.
#[track_caller]
fn assert_answer(name: &str, expected: &Expected, t: u64, answer: Result<Unit<'_>, Refusal>) {
    let (su, signature) = signed(name);
    assert_eq!(verify(&su, &signature, &key(0), expected, t), answer);
}

#[test]
fn a_quote_is_shown_from_its_issue_to_its_term() {
    let shown = || Ok(released(vec![(1, Content::Quote(quote(2000)))]));
    let expired = || Ok(released(vec![(1, Content::Expired)]));
    assert_answer("quote", &expected(), 999, Err(Refusal::Time));
    assert_answer("quote", &expected(), 1000, shown());
    assert_answer("quote", &expected(), 1999, shown());
    assert_answer("quote", &expected(), 2000, expired());
    assert_answer("quote", &expected(), u64::MAX, expired());
}

/// Every item has its own term: the item 1 until 2000, 41 until 2001, 31 until 3000.
#[test]
fn every_item_is_answered_by_itself_and_in_order() {
    let contents = |ended: &[u64]| {
        let verified = Quote {
            text: "A\u{628}\u{1F600}",
            ev: digest(32),
            off: 33,
            len: 34,
            rev: digest(35),
            obj: digest(36),
            orig: digest(37),
            aoff: 38,
            page: Page::Verified {
                fac: digest(42),
                pages: vec![44, 43, 44],
                anchors: vec![digest(45), digest(46), {
                    let mut d = [0; 32];
                    d[30] = 1;
                    d
                }],
            },
            vu: 3000,
        };
        let text_only = Quote {
            page: Page::TextOnly { fac: digest(42) },
            ..quote(2001)
        };
        let mut contents = vec![
            (1, Content::Quote(quote(2000))),
            (31, Content::Quote(verified)),
            (41, Content::Quote(text_only)),
            (51, Content::Withheld(QuoteReason::PermissionDenied)),
            (61, Content::Unsupported { tag: 99 }),
        ];
        for (pid, content) in &mut contents {
            if ended.contains(pid) {
                *content = Content::Expired;
            }
        }
        released(contents)
    };
    for (t, ended) in [
        (1999, &[][..]),
        (2000, &[1]),
        (2001, &[1, 41]),
        (2999, &[1, 41]),
        (3000, &[1, 31, 41]),
    ] {
        assert_answer("items", &expected(), t, Ok(contents(ended)));
    }
}

#[test]
fn a_unit_withheld_as_a_whole_gives_its_reason() {
    let withheld = || Ok(Unit::Withheld(UnitReason::StalePolicy));
    assert_answer("stale-policy", &expected(), 1000, withheld());
    assert_answer("stale-policy", &expected(), u64::MAX, withheld());
    // It passes the same checks as a quote.
    assert_answer("stale-policy", &expected(), 999, Err(Refusal::Time));
    let ppid = digest(10);
    let other = Expected { ppid, ..expected() };
    assert_answer("stale-policy", &other, 1000, Err(Refusal::Policy));
}

#[test]
fn any_changed_byte_is_refused_as_a_signature() {
    let (mut su, mut signature) = signed("quote");
    let refused = |su: &[u8], signature: &[u8; 64]| {
        verify(su, signature, &key(0), &expected(), 1000) == Err(Refusal::Signature)
    };
    for i in 0..su.len() {
        su[i] ^= 1;
        assert!(refused(&su, &signature), "{i}");
        su[i] ^= 1;
    }
    for i in 0..signature.len() {
        signature[i] ^= 1;
        assert!(refused(&su, &signature), "{i} of the signature");
        signature[i] ^= 1;
    }
    assert!(refused(&[], &signature));
    assert!(!refused(&su, &signature));
}

#[test]
fn a_unit_of_another_key_is_refused() {
    let signature = || Err(Refusal::Signature);
    assert_answer("quote-by-another-key", &expected(), 1000, signature());
    // After the key of the device was replaced: the first key signed it, the second is
    // trusted, and the other way round.
    let (su, old) = signed("quote");
    assert_eq!(verify(&su, &old, &key(1), &expected(), 1000), signature());
    assert_answer("quote-again", &expected(), 1500, signature());

    let key = Err(Refusal::Key);
    assert_answer("quote-with-another-key-id", &expected(), 1000, key);
}

#[test]
fn a_quote_issued_again_under_a_new_key_answers_its_own_request_only() {
    let again = Expected {
        context: Context {
            subj: KEYS[1].1,
            ..expected().context
        },
        rqid: digest(8),
        dreq: named("dreq-again"),
        ..expected()
    };
    let (su, signature) = signed("quote-again");
    let answer = |expected| verify(&su, &signature, &key(1), &expected, 1500);
    let shown = released(vec![(1, Content::Quote(quote(2000)))]);
    assert_eq!(answer(again), Ok(shown));
    let former = Expected {
        rqid: digest(7),
        dreq: named("dreq"),
        ..again
    };
    assert_eq!(answer(former), Err(Refusal::Request));
}

/// Each expected field alone, and the two that the unit itself has to have.
#[test]
fn a_unit_for_something_else_is_refused() {
    let context = |change: fn(&mut Context)| {
        let mut other = expected();
        change(&mut other.context);
        assert_answer("quote", &other, 1000, Err(Refusal::Context));
    };
    context(|c| c.subj += 1);
    context(|c| c.ter = 1);
    context(|c| c.pur = 1);
    context(|c| c.loc += 1);
    context(|c| c.sel = Some(digest(3)));
    context(|c| c.sel = None);
    assert_answer("another-ns", &expected(), 1000, Err(Refusal::Context));
    assert_answer("another-schema", &expected(), 1000, Err(Refusal::Context));

    let rqid = Expected {
        rqid: digest(8),
        ..expected()
    };
    assert_answer("quote", &rqid, 1000, Err(Refusal::Request));
    let dreq = Expected {
        dreq: named("dreq-of-length-2"),
        ..expected()
    };
    assert_answer("quote", &dreq, 1000, Err(Refusal::Request));
    let ppid = Expected {
        ppid: digest(10),
        ..expected()
    };
    assert_answer("quote", &ppid, 1000, Err(Refusal::Policy));
    assert_answer("quote", &ppid, 2000, Err(Refusal::Policy));
}

#[test]
fn a_reason_of_a_whole_unit_at_a_quote_is_refused() {
    let format = Err(Refusal::Format);
    assert_answer("quote-stale-policy", &expected(), 1000, format);
}

/// Each time all the later checks fail too.
#[test]
fn the_first_check_that_fails_is_named() {
    let policy = Expected {
        ppid: digest(10),
        ..expected()
    };
    let request = Expected {
        rqid: digest(8),
        ..policy
    };
    let context = Expected {
        context: Context {
            pur: 1,
            ..expected().context
        },
        ..request
    };
    let translation = "translation-with-another-key-id";
    let (su, _) = signed(translation);
    let unsigned = verify(&su, &[0; 64], &key(0), &context, 999);
    assert_eq!(unsigned, Err(Refusal::Signature));
    assert_answer(translation, &context, 999, Err(Refusal::Format));
    let another_key_id = "quote-with-another-key-id";
    assert_answer(another_key_id, &context, 999, Err(Refusal::Key));
    assert_answer("quote", &context, 999, Err(Refusal::Context));
    assert_answer("quote", &request, 999, Err(Refusal::Request));
    assert_answer("quote", &policy, 999, Err(Refusal::Policy));
    assert_answer("quote", &expected(), 999, Err(Refusal::Time));
}

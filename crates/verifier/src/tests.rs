// SPDX-License-Identifier: Apache-2.0
//! The reading of a signed unit, check 2 of V4. The bytes are those of
//! `tests/units/signed.txt`, from the encoder of the tables, with some of them replaced;
//! the places are those of the tables of CODEC.md and docs/specs/signer.md.

use std::ops::Range;

use crate::read::{Meta, SignedUnit, signed_unit};
use crate::{Content, Context, Digest, Item, Page, Quote, QuoteReason, Unit, UnitReason};

fn line(name: &str) -> Vec<u8> {
    let file = include_str!("../tests/units/signed.txt");
    let mut words = file.lines().map(|line| line.split(' '));
    let mut line = words.find(|w| w.clone().next() == Some(name)).unwrap();
    let hex = line.nth(1).unwrap();
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn digest(n: u8) -> Digest {
    let mut d = [0; 32];
    d[31] = n;
    d
}

// The places in "quote": the object, Meta, the unit with its header, its only item.
const HEAD: Range<usize> = 0..36;
const META_CONTEXT: Range<usize> = 84..149;
const META_T: Range<usize> = 149..157;
const META_PPID: Range<usize> = 157..189;
const META_KID: Range<usize> = 189..221;
const UNIT: Range<usize> = 221..632;
const KID: Range<usize> = 230..262;
const PPID: Range<usize> = 262..294;
const CONTEXT: Range<usize> = 294..359;
const T: Range<usize> = 359..367;
const COUNT: Range<usize> = 367..375;
const PID: Range<usize> = 375..383;
/// The kind and the decision.
const KIND: Range<usize> = 383..632;
const DECISION: Range<usize> = 384..632;
const QUOTE_PID: Range<usize> = 385..393;
/// The word without its length.
const WORD: Range<usize> = 401..407;
const QUOTE_KID: Range<usize> = 559..591;
const QUOTE_PPID: Range<usize> = 591..623;
const PAGE: Range<usize> = 623..624;
const LENGTH: usize = 888;

/// "quote" with `new` in the place `at`.
fn with(at: Range<usize>, new: &[u8]) -> Vec<u8> {
    let mut su = line("quote");
    assert_eq!(su.len(), LENGTH);
    su.splice(at, new.iter().copied());
    su
}

/// What is read of a changed unit; `None` if it is refused.
fn unit(su: &[u8]) -> Option<Unit<'_>> {
    Some(signed_unit(su)?.unit)
}

/// The content of the only item.
fn content(su: &[u8]) -> Option<Content<'_>> {
    match unit(su)? {
        Unit::Released(mut items) if items.len() == 1 => Some(items.remove(0).content),
        other => panic!("{other:?}"),
    }
}

#[test]
fn every_field_that_the_checks_need_is_read() {
    let digest_of = |name| <[u8; 32]>::try_from(line(name)).unwrap();
    let su = line("quote");
    let kid = <[u8; 32]>::try_from(&su[META_KID]).unwrap();
    assert_eq!(kid[..4], [0xf6, 0x57, 0x55, 0xb9]);
    let read = signed_unit(&su).unwrap();
    let expected = SignedUnit {
        meta: Meta {
            ns: 0,
            schema: 1,
            rqid: digest(7),
            c: Context {
                subj: 0x4c01_9358_128d_8476,
                ter: 0,
                pur: 0,
                loc: 0x72_7573,
                sel: Some(digest(2)),
            },
            t_s: 1000,
            ppid: digest(9),
            kid,
        },
        unit: Unit::Released(vec![Item {
            pid: 1,
            content: Content::Quote(Quote {
                text: "قلم",
                ev: digest_of("ev"),
                off: 0,
                len: 3,
                rev: digest(2),
                obj: digest(4),
                orig: digest(5),
                aoff: 0,
                page: Page::NoClaim,
                vu: 2000,
            }),
        }]),
        dreq: digest_of("dreq"),
        key_id: read.key_id,
    };
    assert_eq!(read.key_id[..8], 0x4c01_9358_128d_8476_u64.to_be_bytes());
    assert_eq!(read, expected);
}

/// Both refusals of a changed length, at every place.
#[test]
fn a_part_of_a_unit_and_a_unit_with_more_bytes_are_refused() {
    for name in ["quote", "stale-policy", "items"] {
        let su = line(name);
        assert!(signed_unit(&su).is_some(), "{name}");
        for end in 0..su.len() {
            assert_eq!(signed_unit(&su[..end]), None, "{name}, {end}");
        }
        assert_eq!(signed_unit(&[&su[..], &[0]].concat()), None, "{name}");
    }
}

#[test]
fn another_label_or_scheme_of_the_object_is_refused() {
    for i in HEAD {
        let mut su = line("quote");
        su[i] ^= 1;
        assert_eq!(signed_unit(&su), None, "{i}");
    }
}

/// The header has to repeat Meta, and the quote the item and the header. Any other field
/// may have another value: nothing in the unit says that it is wrong.
#[test]
fn the_fields_that_stand_twice_are_equal() {
    let in_meta = [META_CONTEXT, META_T, META_PPID, META_KID];
    let in_header = [CONTEXT, T, PPID, KID];
    let in_item = [PID, QUOTE_PID, QUOTE_KID, QUOTE_PPID];
    for i in [in_meta, in_header, in_item]
        .into_iter()
        .flatten()
        .flatten()
    {
        let mut su = line("quote");
        su[i] ^= 2;
        assert_eq!(signed_unit(&su), None, "{i}");
    }
    // ns, schema and rqid, then uid, from `ev` to `aoff`, `vu` and the digests to the end.
    for i in (36..84).chain(222..230).chain(407..559).chain(624..LENGTH) {
        let mut su = line("quote");
        su[i] ^= 2;
        assert!(signed_unit(&su).is_some(), "{i}");
    }
}

#[test]
fn a_reason_stands_only_in_its_place() {
    use QuoteReason::*;
    use UnitReason::*;
    let of_unit = [
        MalformedUnit,
        InvalidSnapshot,
        InvalidPolicy,
        StalePolicy,
        InvalidContext,
        InvalidUnit,
    ];
    let of_quote = [
        MissingEntry,
        EvidenceRevoked,
        BadSpan,
        UnverifiedBoundary,
        ContextMismatch,
        PermissionDenied,
        PermissionUnknown,
        PermissionRevoked,
        UnverifiedPage,
    ];
    // The scheme has 26 reasons, 0-25.
    for reason in 0..=u8::MAX {
        let n = usize::from(reason);
        let expected = of_unit.get(n).map(|r| Unit::Withheld(*r));
        assert_eq!(unit(&with(UNIT, &[1, reason])), expected, "unit, {n}");

        let expected = n.checked_sub(6).and_then(|n| of_quote.get(n));
        let expected = expected.map(|r| Content::Withheld(*r));
        assert_eq!(content(&with(DECISION, &[2, reason])), expected, "KQ, {n}");

        let unknown = [&[2][..], &99u64.to_be_bytes(), &[2, reason]].concat();
        let expected = (reason == 15).then_some(Content::Unsupported { tag: 99 });
        assert_eq!(content(&with(KIND, &unknown)), expected, "KX, {n}");
    }
}

#[test]
fn an_unknown_kind_has_a_tag_that_the_scheme_does_not_know() {
    for (tag, known) in [(0, true), (1, true), (2, false), (u64::MAX, false)] {
        let item = [&[2][..], &tag.to_be_bytes(), &[2, 15]].concat();
        let expected = (!known).then_some(Content::Unsupported { tag });
        assert_eq!(content(&with(KIND, &item)), expected, "{tag}");
    }
}

/// A translation, as a kind and as a decision; a quote under an unknown kind; and the
/// numbers of constructors that the scheme does not have. After such a number stands what
/// would be read after each of the known ones.
#[test]
fn any_other_kind_and_decision_is_refused() {
    let quote = &line("quote")[DECISION];
    let tag = 99u64.to_be_bytes();
    assert_eq!(signed_unit(&line("translation-with-another-key-id")), None);
    let qref = 1u64.to_be_bytes();
    for kind in [
        [&[1][..], &qref, &[2, 6]].concat(),
        [&[1][..], &qref, &[2, 15]].concat(),
        [&[1][..], &qref, &[2, 16]].concat(),
        [&[1][..], &qref, quote].concat(),
        [&[2][..], &tag, quote].concat(),
        [&[2][..], &tag, &[0, 15]].concat(),
        [&[2][..], &tag, &[1, 15]].concat(),
        [&[2][..], &tag, &[3, 15]].concat(),
        [&[3][..], quote].concat(),
        [&[3][..], &tag, &[2, 15]].concat(),
        [&[0, 1][..], &quote[1..]].concat(),
        [&[0, 3][..], &quote[1..]].concat(),
        vec![0, 1, 6],
        vec![0, 3, 6],
    ] {
        assert_eq!(signed_unit(&with(KIND, &kind)), None, "{kind:?}");
    }
    let mut su = line("quote");
    su[UNIT.start] = 2;
    assert_eq!(signed_unit(&su), None);
    assert_eq!(signed_unit(&with(UNIT, &[2, 3])), None);
}

/// In "quote" the territory and the purpose are equal, and a revision is selected.
#[test]
fn a_context_has_its_fields_in_order_and_may_have_no_selection() {
    let context = |option: u8| {
        let mut c = [1u64, 2, 3, 4].map(u64::to_be_bytes).concat();
        c.push(option);
        // In Meta and in the header alike; the later place first.
        let mut su = line("quote");
        su.splice(CONTEXT, c.iter().copied());
        su.splice(META_CONTEXT, c);
        Some(signed_unit(&su)?.meta.c)
    };
    let read = Context {
        subj: 1,
        ter: 2,
        pur: 3,
        loc: 4,
        sel: None,
    };
    assert_eq!(context(0), Some(read));
    assert_eq!(context(2), None);
}

#[test]
fn a_page_is_read_and_its_anchors_ascend_strictly() {
    let fac = digest(42);
    let text_only = [&[2][..], &fac].concat();
    let page = |su: &[u8]| match content(su)? {
        Content::Quote(quote) => Some(quote.page),
        other => panic!("{other:?}"),
    };
    assert_eq!(page(&with(PAGE, &text_only)), Some(Page::TextOnly { fac }));
    let unknown = [&[3][..], &fac].concat();
    assert_eq!(page(&with(PAGE, &unknown)), None);

    // A digest that is greater by its first byte, and less by the last one.
    let mut high = [0; 32];
    high[0] = 1;
    for (anchors, accepted) in [
        (vec![], true),
        (vec![digest(5)], true),
        (vec![digest(5), digest(6), high], true),
        (vec![digest(5), digest(5)], false),
        (vec![high, digest(5)], false),
        (vec![digest(5), digest(7), digest(6)], false),
    ] {
        let mut verified = [&[1][..], &fac, &2u64.to_be_bytes()].concat();
        // The pages are a list: any order.
        verified.extend([44u64, 43].map(u64::to_be_bytes).concat());
        verified.extend((anchors.len() as u64).to_be_bytes());
        verified.extend(anchors.concat());
        let expected = accepted.then(|| Page::Verified {
            fac,
            pages: vec![44, 43],
            anchors: anchors.clone(),
        });
        assert_eq!(page(&with(PAGE, &verified)), expected, "{anchors:?}");
    }
}

/// As in the codec: nothing is normalized, and no scalar is refused.
#[test]
fn a_text_is_strict_utf8() {
    let text = |bytes: &[u8]| {
        let su = with(WORD, bytes);
        match content(&su)? {
            Content::Quote(quote) => Some(quote.text.to_string()),
            other => panic!("{other:?}"),
        }
    };
    for valid in ["e\u{301}\u{202E}", "\u{FEFF}\0é"] {
        assert_eq!(text(valid.as_bytes()).as_deref(), Some(valid));
    }
    // An overlong form, a surrogate, a cut scalar, a byte alone.
    assert_eq!(text(b"\xC0\x80abcd"), None);
    assert_eq!(text(b"\xED\xA0\x80abc"), None);
    assert_eq!(text(b"abcde\xD9"), None);
    assert_eq!(text(b"\xFFabcde"), None);
}

/// A declared length that the input does not have is refused, and no memory is taken
/// for it.
#[test]
fn a_declared_length_is_not_believed() {
    for place in [0..8, COUNT, 393..401] {
        for length in [u64::MAX, 1 << 40] {
            let su = with(place.clone(), &length.to_be_bytes());
            assert_eq!(signed_unit(&su), None, "{place:?}, {length}");
        }
    }
    for lists in [&[u64::MAX][..], &[0, u64::MAX], &[0, 1 << 60]] {
        let mut verified = [&[1][..], &digest(42)].concat();
        verified.extend(lists.iter().flat_map(|n| n.to_be_bytes()));
        assert_eq!(signed_unit(&with(PAGE, &verified)), None, "{lists:?}");
    }
}

#[test]
fn a_released_unit_may_have_no_items() {
    let su = with(COUNT.start..UNIT.end, &[0; 8]);
    assert_eq!(unit(&su), Some(Unit::Released(vec![])));
}

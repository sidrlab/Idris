// SPDX-License-Identifier: MPL-2.0
//! The unit released, G7-G9: every field from its own source, the items those
//! of the skeleton in its order.

use idris_core::*;
use idris_evidence_core::*;

use crate::request::*;
use crate::world::{aid, anchor, digest, ev, fac, rev};

fn released(x: &Request) -> (UnitHeader, Vec<ReleaseItem>) {
    match x.answer() {
        ReleaseUnit::Released { header, items } => (header, items),
        ReleaseUnit::Withheld(why) => panic!("withheld: {why:?}"),
    }
}

fn refused(pid: u64, why: QuoteRefusal) -> ReleaseItem {
    ReleaseItem::Quote {
        pid: PropId(pid),
        decision: Err(why),
    }
}

#[test]
fn a_released_quote_and_its_header_name_what_they_rest_on() {
    let mut x = request();
    x.w.c.sel = Some(rev(10));
    x.w.m.anchors = vec![anchor(1, 101, 2, 7)];
    let page = Some(PageRequest {
        fac: fac(40),
        fallback: false,
    });
    *x.items() = vec![SkeletonItem::Quote(QuoteItem {
        pid: PropId(8),
        ev: ev(1),
        off: 1,
        len: 2,
        preq: page,
    })];
    let header = UnitHeader {
        uid: UnitId(9),
        kid: digest(2),
        ppid: PolicyId(digest(3)),
        c: RequestContext {
            subj: SubjId(4),
            ter: TerrId(5),
            pur: PurpId(6),
            loc: Lang(7),
            sel: Some(rev(10)),
        },
        at: Time(50),
    };
    let q = QuoteOut {
        pid: PropId(8),
        txt: vec!['B', 'C'],
        ev: ev(1),
        off: 1,
        len: 2,
        rev: rev(10),
        obj: ObjId(digest(20)),
        orig: OriginId(digest(30)),
        aoff: 101,
        kid: digest(2),
        ppid: PolicyId(digest(3)),
        page: PageState::Verified {
            fac: fac(40),
            pages: vec![PageIdx(7)],
            anchors: vec![aid(1)],
        },
        vu: Time(900),
    };
    let items = vec![ReleaseItem::Quote {
        pid: PropId(8),
        decision: Ok(q),
    }];
    assert_eq!(x.answer(), ReleaseUnit::Released { header, items });
}

#[test]
fn the_items_keep_their_order_numbers_and_kinds() {
    let mut x = request();
    // Neither the numbers nor the kinds nor the tags are sorted.
    *x.items() = vec![
        unknown(6, 3),
        quote(8, 0, 9),
        unknown(2, 3),
        SkeletonItem::Quote(QuoteItem {
            pid: PropId(5),
            ev: ev(9),
            ..x.w.s
        }),
    ];
    let expected = vec![
        ReleaseItem::Unknown {
            pid: PropId(6),
            tag: 3,
        },
        refused(8, QuoteRefusal::BadSpan),
        ReleaseItem::Unknown {
            pid: PropId(2),
            tag: 3,
        },
        refused(5, QuoteRefusal::MissingEntry),
    ];
    assert_eq!(released(&x).1, expected);
}

#[test]
fn a_refused_quote_withholds_neither_the_quote_before_it_nor_the_one_after() {
    let mut x = request();
    *x.items() = vec![quote(1, 0, 2), quote(2, 0, 0), quote(3, 2, 2)];
    let texts: Vec<Option<String>> = released(&x)
        .1
        .into_iter()
        .map(|item| match item {
            ReleaseItem::Quote { decision, .. } => decision.ok().map(|q| q.txt.iter().collect()),
            ReleaseItem::Unknown { .. } => panic!("no such item"),
        })
        .collect();
    let some = |x: &str| Some(x.to_string());
    assert_eq!(texts, [some("AB"), None, some("CD")]);
}

#[test]
fn the_context_and_the_boundaries_of_the_request_reach_its_quotes() {
    let mut x = request();
    x.w.c.sel = Some(rev(11));
    let expected = vec![refused(8, QuoteRefusal::ContextMismatch)];
    assert_eq!(released(&x).1, expected);
    // The span starts at position 1 of the window.
    let mut x = request();
    x.w.no = vec![1];
    let expected = vec![refused(8, QuoteRefusal::BadSpan)];
    assert_eq!(released(&x).1, expected);
}

#[test]
fn the_number_of_an_item_may_not_be_repeated() {
    let cases = [
        ("two quotes", vec![quote(1, 0, 4), quote(1, 0, 2)]),
        ("two unknown", vec![unknown(1, 3), unknown(1, 4)]),
        ("of two kinds", vec![quote(1, 0, 4), unknown(1, 3)]),
        ("of two kinds", vec![unknown(1, 3), quote(1, 0, 4)]),
        ("apart", vec![unknown(1, 3), quote(2, 0, 4), unknown(1, 3)]),
        (
            "the last",
            vec![unknown(2, 3), unknown(3, 3), quote(3, 0, 4)],
        ),
    ];
    for (name, items) in cases {
        let mut x = request();
        *x.items() = items;
        assert_eq!(x.refusal(), Some(UnitRefusal::InvalidUnit), "{name}");
    }
}

#[test]
fn a_unit_has_at_most_n_max_items() {
    for (n_max, n, refusal) in [
        (0, 0, None),
        (0, 1, Some(UnitRefusal::InvalidUnit)),
        (3, 3, None),
        (3, 4, Some(UnitRefusal::InvalidUnit)),
        (1 << 32, 1, None),
        (u64::MAX, 5, None),
    ] {
        let mut x = request();
        x.n_max = n_max;
        *x.items() = (0..n).map(|pid| unknown(pid, 3)).collect();
        assert_eq!(x.refusal(), refusal, "{n} of {n_max}");
    }
}

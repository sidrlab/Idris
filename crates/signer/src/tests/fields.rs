// SPDX-License-Identifier: MPL-2.0
//! Every field from the gate through the signed bytes to the answer of V4, which reads them
//! with code of its own.

use idris_codec::*;
use idris_core::*;
use idris_evidence_core::*;
use idris_graphemes::Unicode18;
use idris_verifier as v4;

use super::device::Device;
use super::{RUSSIAN, addressed, addressed_anchor, anchor, digest, next_policy, seed, word};
use crate::Signed;
use crate::assemble::assemble;

/// The unit that V4 has to read, field by field.
fn read_back(unit: &ReleaseUnit) -> v4::Unit<'static> {
    match unit {
        ReleaseUnit::Withheld(reason) => v4::Unit::Withheld(match reason {
            UnitRefusal::MalformedUnit => v4::UnitReason::MalformedUnit,
            UnitRefusal::InvalidSnapshot => v4::UnitReason::InvalidSnapshot,
            UnitRefusal::InvalidPolicy => v4::UnitReason::InvalidPolicy,
            UnitRefusal::StalePolicy => v4::UnitReason::StalePolicy,
            UnitRefusal::InvalidUnit => v4::UnitReason::InvalidUnit,
        }),
        ReleaseUnit::Released { items, .. } => {
            v4::Unit::Released(items.iter().map(read_back_item).collect())
        }
    }
}

fn read_back_item(item: &ReleaseItem) -> v4::Item<'static> {
    match item {
        ReleaseItem::Quote { pid, decision } => v4::Item {
            pid: pid.0,
            content: match decision {
                Ok(quote) => v4::Content::Quote(read_back_quote(quote)),
                Err(reason) => v4::Content::Withheld(match reason {
                    QuoteRefusal::MissingEntry => v4::QuoteReason::MissingEntry,
                    QuoteRefusal::EvidenceRevoked => v4::QuoteReason::EvidenceRevoked,
                    QuoteRefusal::BadSpan => v4::QuoteReason::BadSpan,
                    QuoteRefusal::UnverifiedBoundary => v4::QuoteReason::UnverifiedBoundary,
                    QuoteRefusal::ContextMismatch => v4::QuoteReason::ContextMismatch,
                    QuoteRefusal::PermissionDenied => v4::QuoteReason::PermissionDenied,
                    QuoteRefusal::PermissionUnknown => v4::QuoteReason::PermissionUnknown,
                    QuoteRefusal::PermissionRevoked => v4::QuoteReason::PermissionRevoked,
                    QuoteRefusal::UnverifiedPage => v4::QuoteReason::UnverifiedPage,
                }),
            },
        },
        ReleaseItem::Unknown { pid, tag } => v4::Item {
            pid: pid.0,
            content: v4::Content::Unsupported { tag: *tag },
        },
    }
}

/// Its `kid` and `ppid` are those of the unit; V4 checks it and does not give them.
fn read_back_quote(quote: &QuoteOut) -> v4::Quote<'static> {
    v4::Quote {
        text: quote.txt.iter().collect::<String>().leak(),
        ev: quote.ev.0.0,
        off: quote.off,
        len: quote.len,
        rev: quote.rev.0.0,
        obj: quote.obj.0.0,
        orig: quote.orig.0.0,
        aoff: quote.aoff,
        page: match &quote.page {
            PageState::NoClaim => v4::Page::NoClaim,
            PageState::Verified {
                fac,
                pages,
                anchors,
            } => v4::Page::Verified {
                fac: fac.0.0,
                pages: pages.iter().map(|page| page.0).collect(),
                anchors: anchors.iter().map(|aid| aid.0.0).collect(),
            },
            PageState::TextOnly { fac } => v4::Page::TextOnly { fac: fac.0.0 },
        },
        vu: quote.vu.0,
    }
}

/// The context that the contract gives to a unit under the current key.
fn context(device: &Device) -> RequestContext {
    let key_id = device.key().unwrap();
    RequestContext {
        subj: SubjId(u64::from_be_bytes(key_id.0[..8].try_into().unwrap())),
        ter: TerrId(0),
        pur: PurpId(0),
        loc: RUSSIAN,
        sel: Some(device.entry.rev),
    }
}

/// What the core expects now of the answer to the request `n` with `fb`. The address of the
/// request is made of the same context as the one that Meta has to have.
fn expected(device: &Device, n: u8, fb: bool) -> v4::Expected {
    expected_in(RUSSIAN, device, n, fb)
}

/// The same for a request made in the language `loc`.
fn expected_in(loc: Lang, device: &Device, n: u8, fb: bool) -> v4::Expected {
    let (context, entry) = (context(device), &device.entry);
    let c = RequestContext { loc, ..context };
    let request = write_request(&QuoteRequest {
        rqid: digest(n),
        c,
        rev: entry.rev,
        aoff: entry.base,
        len: entry.txt.len() as u64,
        preq: Some(PageRequest {
            fac: FacId(entry.obj.0),
            fallback: fb,
        }),
    });
    v4::Expected {
        context: v4::Context {
            subj: c.subj.0,
            ter: c.ter.0,
            pur: c.pur.0,
            loc: c.loc.0,
            sel: c.sel.map(|rev| rev.0.0),
        },
        rqid: digest(n).0,
        dreq: request.address.0,
        ppid: device.store().current_policy().unwrap().unwrap().pid.0.0,
    }
}

/// The current key, as V4 takes it.
fn trusted(device: &Device) -> v4::ReleaseKey {
    let key = device.store().current_release_key().unwrap().unwrap();
    v4::ReleaseKey::from_bytes(&key.public).unwrap()
}

fn verify<'a>(
    signed: &'a Signed,
    device: &Device,
    expected: &v4::Expected,
    t: u64,
) -> Result<v4::Unit<'a>, v4::Refusal> {
    v4::verify(&signed.su, &signed.signature, &trusted(device), expected, t)
}

/// "قلم كتاب", [5, 13) of the revision 2.
fn two_words() -> Entry {
    addressed(Entry {
        rlen: Some(20),
        base: 5,
        txt: "قلم كتاب".chars().collect(),
        cl: "هذا، ".chars().collect(),
        cr: " آخر".chars().collect(),
        ..word()
    })
}

/// A unit with every kind of item and every kind of page.
#[test]
fn v4_gives_every_field_of_the_answer_of_the_gate() {
    let entry = two_words();
    let mut anchors = [(5, 6, 3), (11, 9, 4)].map(|(off, len, page)| {
        let page = PageIdx(page);
        addressed_anchor(Anchor {
            page,
            ..anchor(2, 4, off, len)
        })
    });
    anchors.sort_by_key(|a| a.aid);
    // The third one is of another revision at the same place.
    let stored = [&anchors[..], &[anchor(3, 4, 5, 6)]].concat();
    let device = Device::ready_with(std::slice::from_ref(&entry), &stored);
    let quote = |pid, ev, off, len, page: Option<(u8, bool)>| {
        SkeletonItem::Quote(QuoteItem {
            pid: PropId(pid),
            ev,
            off,
            len,
            preq: page.map(|(fac, fallback)| PageRequest {
                fac: FacId(digest(fac)),
                fallback,
            }),
        })
    };
    let ev = entry.id;
    let sk = Skeleton {
        uid: UnitId(1),
        items: vec![
            quote(11, ev, 0, 3, None),
            quote(12, ev, 4, 4, Some((4, false))),
            quote(13, ev, 4, 4, Some((7, true))),
            quote(14, ev, 4, 4, Some((7, false))),
            quote(15, ev, 4, 5, None),
            quote(16, EvId(digest(99)), 0, 3, None),
            SkeletonItem::Unknown {
                pid: PropId(17),
                tag: 9,
                body: vec![],
            },
        ],
    };
    let bytes = write_skeleton(&sk).unwrap();
    let prepared = device.prepare_skeleton(1000, &bytes).unwrap();
    let signed = device.sign(1500, prepared).unwrap();

    let m = assemble(&sk, &entry, &anchors);
    let manifest = write_manifest(&m).unwrap();
    assert_eq!(signed.manifest, manifest);
    let policy = device
        .store()
        .snapshot(|| Time(1500), digest(7))
        .unwrap()
        .policy;
    let c = context(&device);
    let kid = manifest.address;
    let unit = gate_a(
        &Unicode18,
        N_MAX,
        kid,
        &m,
        &policy.unwrap(),
        &c,
        Time(1000),
        Some(&sk),
    );
    let expected = expected(&device, 7, true);
    let answer = verify(&signed, &device, &expected, 1500);
    assert_eq!(answer.as_ref(), Ok(&read_back(&unit)));

    let Ok(v4::Unit::Released(items)) = answer else {
        panic!("{answer:?}");
    };
    let quote = |i: usize| match &items[i].content {
        v4::Content::Quote(quote) => quote,
        other => panic!("{other:?}"),
    };
    assert_eq!((quote(0).text, quote(0).aoff), ("قلم", 5));
    assert_eq!(quote(0).page, v4::Page::NoClaim);
    assert_eq!((quote(1).text, quote(1).off, quote(1).aoff), ("كتاب", 4, 9));
    let page = v4::Page::Verified {
        fac: digest(4).0,
        pages: vec![3, 4],
        anchors: anchors.map(|a| a.aid.0.0).to_vec(),
    };
    assert_eq!(quote(1).page, page);
    assert_eq!(quote(2).page, v4::Page::TextOnly { fac: digest(7).0 });
    let withheld = [
        v4::Content::Withheld(v4::QuoteReason::UnverifiedPage),
        v4::Content::Withheld(v4::QuoteReason::BadSpan),
        v4::Content::Withheld(v4::QuoteReason::MissingEntry),
        v4::Content::Unsupported { tag: 9 },
    ];
    for (item, content) in items[3..].iter().zip(&withheld) {
        assert_eq!(&item.content, content);
    }
}

/// Obligation 4 of docs/specs/signer.md broken: a quote of another entry, stored too, is
/// withheld, and that of the place asked for keeps its page.
#[test]
fn a_quote_of_another_entry_takes_nothing_from_the_one_asked_for() {
    let entry = |rev, base| {
        addressed(Entry {
            rev: RevId(digest(rev)),
            rlen: Some(20),
            base,
            cr: vec![' '],
            ..word()
        })
    };
    let [foreign, own, next] = [entry(3, 0), entry(2, 0), entry(2, 4)];
    let entries = [foreign.clone(), own.clone(), next.clone()];
    // Each of the three has an Anchor of its own.
    let anchors = [anchor(3, 4, 0, 3), anchor(2, 4, 0, 3), anchor(2, 4, 4, 3)];
    let device = Device::ready_with(&[own.clone(), foreign, next], &anchors);
    let page = PageRequest {
        fac: FacId(digest(4)),
        fallback: false,
    };
    let items = (1..).zip(&entries).map(|(pid, e)| {
        SkeletonItem::Quote(QuoteItem {
            pid: PropId(pid),
            ev: e.id,
            off: 0,
            len: 3,
            preq: Some(page),
        })
    });
    let uid = UnitId(1);
    let sk = Skeleton {
        uid,
        items: items.collect(),
    };
    let bytes = write_skeleton(&sk).unwrap();
    let prepared = device.prepare_skeleton(1000, &bytes).unwrap();
    let signed = device.sign(1000, prepared).unwrap();
    let m = Manifest {
        schema: SCHEMA,
        entries: vec![own],
        anchors: vec![anchors[1].clone()],
    };
    assert_eq!(signed.manifest, write_manifest(&m).unwrap());

    let expected = expected(&device, 7, true);
    let Ok(v4::Unit::Released(items)) = verify(&signed, &device, &expected, 1000) else {
        panic!("not released");
    };
    let missing = v4::Content::Withheld(v4::QuoteReason::MissingEntry);
    assert_eq!((&items[0].content, &items[2].content), (&missing, &missing));
    let v4::Content::Quote(quote) = &items[1].content else {
        panic!("{:?}", items[1].content);
    };
    let page = v4::Page::Verified {
        fac: digest(4).0,
        pages: vec![0],
        anchors: vec![anchors[1].aid.0.0],
    };
    assert_eq!(quote.page, page);
}

/// The units are made by hand: the gate does not give all reasons for one skeleton.
#[test]
fn v4_gives_every_reason_as_it_was_written() {
    let device = Device::ready();
    let expected = expected(&device, 7, true);
    let key_id = device.key().unwrap();
    let c = context(&device);
    let (kid, ppid, at) = (digest(8), PolicyId(Digest(expected.ppid)), Time(1000));
    let reasons = [
        QuoteRefusal::MissingEntry,
        QuoteRefusal::EvidenceRevoked,
        QuoteRefusal::BadSpan,
        QuoteRefusal::UnverifiedBoundary,
        QuoteRefusal::ContextMismatch,
        QuoteRefusal::PermissionDenied,
        QuoteRefusal::PermissionUnknown,
        QuoteRefusal::PermissionRevoked,
        QuoteRefusal::UnverifiedPage,
    ];
    let items = (1..).map(PropId).zip(reasons).map(|(pid, reason)| {
        let decision = Err(reason);
        ReleaseItem::Quote { pid, decision }
    });
    let uid = UnitId(1);
    let header = UnitHeader {
        uid,
        kid,
        ppid,
        c,
        at,
    };
    let released = ReleaseUnit::Released {
        header,
        items: items.collect(),
    };
    let withheld = [
        UnitRefusal::MalformedUnit,
        UnitRefusal::InvalidSnapshot,
        UnitRefusal::InvalidPolicy,
        UnitRefusal::StalePolicy,
        UnitRefusal::InvalidUnit,
    ];
    let mut units = withheld.map(ReleaseUnit::Withheld).to_vec();
    units.push(released);
    for unit in units {
        let object = write_signed_unit(&SignedUnit {
            meta: Meta {
                rqid: digest(7),
                c,
                t_s: at,
                ppid,
                kid,
            },
            unit: unit.clone(),
            dsk: digest(3),
            dreq: Digest(expected.dreq),
            inputs: Inputs::none(),
            key_id,
        });
        let su = object.unwrap().bytes;
        let signature = seed(0).sign(&su);
        let answer = v4::verify(&su, &signature, &trusted(&device), &expected, 1000);
        assert_eq!(answer, Ok(read_back(&unit)));
    }
}

#[test]
fn a_repeated_release_answers_the_same_request_until_the_key_is_replaced() {
    let device = Device::ready();
    let release = |t, n| {
        let skeleton = device.skeleton(true);
        let prepared = device.prepare_request(t, digest(n), &skeleton).unwrap();
        device.sign(t, prepared).unwrap()
    };
    let first_expected = expected(&device, 7, true);
    let first = release(1000, 7);
    let second = release(1200, 7);
    assert_ne!(first.su, second.su);
    for signed in [&first, &second] {
        assert!(verify(signed, &device, &first_expected, 1200).is_ok());
    }

    device.replace_lost_key(1300);
    assert_eq!(device.ask(1300, 8, true), digest(8));
    let new_expected = expected(&device, 8, true);
    let third = release(1500, 8);
    assert!(verify(&third, &device, &new_expected, 1500).is_ok());
    let old = verify(&second, &device, &first_expected, 1500);
    assert_eq!(old, Err(v4::Refusal::Signature));
    // The subject is the current one, only the stored request is old.
    let old_request = v4::Expected {
        rqid: first_expected.rqid,
        dreq: first_expected.dreq,
        ..new_expected
    };
    let mixed = verify(&third, &device, &old_request, 1500);
    assert_eq!(mixed, Err(v4::Refusal::Request));
}

/// A new policy: the core issues the unit again, with the request as it was.
#[test]
fn a_unit_of_an_older_policy_is_issued_again() {
    let device = Device::ready();
    let prepared = device.prepare(1000).unwrap();
    let signed = device.sign(1000, prepared).unwrap();
    device.publish(1100, &next_policy());
    let expected = expected(&device, 7, true);
    let old = verify(&signed, &device, &expected, 1100);
    assert_eq!(old, Err(v4::Refusal::Policy));
    let prepared = device.prepare(1100).unwrap();
    let signed = device.sign(1100, prepared).unwrap();
    assert!(verify(&signed, &device, &expected, 1100).is_ok());
}

#[test]
fn the_unit_has_the_language_of_its_request() {
    let device = Device::ready();
    // ara
    let loc = Lang(0x61_7261);
    assert_eq!(device.ask_in(loc, 500, 8, true), digest(8));
    let prepared = device.prepare_request(1000, digest(8), &device.skeleton(true));
    let signed = device.sign(1000, prepared.unwrap()).unwrap();
    let expected = expected_in(loc, &device, 8, true);
    assert!(verify(&signed, &device, &expected, 1000).is_ok());
}

/// Two requests of one place differ in the demand of the page, and so do their addresses.
#[test]
fn the_request_says_whether_the_page_is_demanded() {
    let device = Device::ready();
    assert_eq!(device.ask(500, 8, false), digest(8));
    let skeleton = device.skeleton(false);
    let prepared = device.prepare_request(1000, digest(8), &skeleton).unwrap();
    let signed = device.sign(1000, prepared).unwrap();
    let answer = verify(&signed, &device, &expected(&device, 8, false), 1000);
    let Ok(v4::Unit::Released(items)) = answer else {
        panic!("{answer:?}");
    };
    let withheld = v4::Content::Withheld(v4::QuoteReason::UnverifiedPage);
    assert_eq!(items[0].content, withheld);
    let other = verify(&signed, &device, &expected(&device, 8, true), 1000);
    assert_eq!(other, Err(v4::Refusal::Request));
}

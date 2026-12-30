// SPDX-License-Identifier: MPL-2.0
//! Every field from the gate through the signed bytes to the answer of V4, which reads them
//! with code of its own.

use idris_codec::*;
use idris_core::*;
use idris_evidence_core::*;
use idris_graphemes::Unicode18;
use idris_verifier as v4;

use super::device::{Device, request};
use super::{addressed, addressed_anchor, anchor, digest, next_policy, seed, skeleton, word};
use crate::assemble::assemble;
use crate::{Request, Signed};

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

/// The context that the contract gives to a unit under the key `key_id`.
fn context(key_id: Digest, rq: &Request<'_>) -> RequestContext {
    RequestContext {
        subj: SubjId(u64::from_be_bytes(key_id.0[..8].try_into().unwrap())),
        ter: TerrId(0),
        pur: PurpId(0),
        loc: rq.loc,
        sel: Some(rq.rev),
    }
}

/// What the core expects of the answer to `rq` now. The address of the request is made of
/// the same context as the one that Meta has to have.
fn expected(device: &Device, rq: &Request<'_>) -> v4::Expected {
    let c = context(device.key().unwrap(), rq);
    let request = write_request(&QuoteRequest {
        rqid: rq.rqid,
        c,
        rev: rq.rev,
        aoff: rq.aoff,
        len: rq.len,
        preq: rq.preq,
    });
    v4::Expected {
        context: v4::Context {
            subj: c.subj.0,
            ter: c.ter.0,
            pur: c.pur.0,
            loc: c.loc.0,
            sel: c.sel.map(|rev| rev.0.0),
        },
        rqid: rq.rqid.0,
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
    let entries = [two_words()];
    let anchors = [(5, 6, 3), (11, 9, 4)].map(|(off, len, page)| {
        let page = PageIdx(page);
        addressed_anchor(Anchor {
            page,
            ..anchor(2, 6, off, len)
        })
    });
    // The third one is of another revision at the same place.
    let device = Device::with_anchors(&[&anchors[..], &[anchor(3, 6, 5, 6)]].concat());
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
    let ev = entries[0].id;
    let sk = Skeleton {
        uid: UnitId(1),
        items: vec![
            quote(11, ev, 0, 3, None),
            quote(12, ev, 4, 4, Some((6, false))),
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
    let rq = Request {
        aoff: 5,
        len: 8,
        preq: Some(PageRequest {
            fac: FacId(digest(6)),
            fallback: true,
        }),
        ..request(7, &bytes, &entries)
    };
    let prepared = device.prepare_request(1000, &rq).unwrap();
    let signed = device.sign(1500, prepared).unwrap();

    let m = assemble(&sk, &entries, &anchors);
    let manifest = write_manifest(&m).unwrap();
    assert_eq!(signed.manifest, manifest);
    let policy = device
        .store()
        .snapshot(|| Time(1500), rq.rev)
        .unwrap()
        .policy;
    let c = context(device.key().unwrap(), &rq);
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
    let expected = expected(&device, &rq);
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
    let mut aids = anchors.map(|a| a.aid.0.0);
    aids.sort();
    let page = v4::Page::Verified {
        fac: digest(6).0,
        pages: vec![3, 4],
        anchors: aids.to_vec(),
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

/// Obligation 4 of docs/specs/signer.md broken: the quote of another revision is withheld, and
/// that of the selected one keeps its page, whatever the order of the entries.
#[test]
fn a_quote_of_another_revision_takes_nothing_from_the_selected_one() {
    let anchors = [anchor(2, 6, 0, 3), anchor(3, 6, 0, 3)];
    let device = Device::with_anchors(&anchors);
    let foreign = |orig| {
        addressed(Entry {
            rev: RevId(digest(3)),
            orig: OriginId(digest(orig)),
            ..word()
        })
    };
    let entries = [foreign(5), word(), foreign(6)];
    let page = PageRequest {
        fac: FacId(digest(6)),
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
    let rq = Request {
        preq: Some(page),
        ..request(7, &bytes, &entries)
    };
    let prepared = device.prepare_request(1000, &rq).unwrap();
    let signed = device.sign(1000, prepared).unwrap();
    let m = assemble(&sk, &entries, &anchors[..1]);
    assert_eq!(m.anchors, anchors[..1]);
    assert_eq!(signed.manifest, write_manifest(&m).unwrap());

    let expected = expected(&device, &rq);
    let Ok(v4::Unit::Released(items)) = verify(&signed, &device, &expected, 1000) else {
        panic!("not released");
    };
    let mismatch = v4::Content::Withheld(v4::QuoteReason::ContextMismatch);
    assert_eq!(
        (&items[0].content, &items[2].content),
        (&mismatch, &mismatch)
    );
    let v4::Content::Quote(quote) = &items[1].content else {
        panic!("{:?}", items[1].content);
    };
    let page = v4::Page::Verified {
        fac: digest(6).0,
        pages: vec![0],
        anchors: vec![anchors[0].aid.0.0],
    };
    assert_eq!(quote.page, page);
}

/// The units are made by hand: the gate does not give all reasons for one skeleton.
#[test]
fn v4_gives_every_reason_as_it_was_written() {
    let device = Device::ready();
    let rq = request(7, b"", &[]);
    let expected = expected(&device, &rq);
    let key_id = device.key().unwrap();
    let c = context(key_id, &rq);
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
                rqid: rq.rqid,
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
    let (bytes, entries) = (skeleton(vec![]), [word()]);
    let release = |t, rq| {
        let prepared = device.prepare_request(t, rq).unwrap();
        device.sign(t, prepared).unwrap()
    };
    let rq = request(7, &bytes, &entries);
    let first_expected = expected(&device, &rq);
    let first = release(1000, &rq);
    let second = release(1200, &rq);
    assert_ne!(first.su, second.su);
    for signed in [&first, &second] {
        assert!(verify(signed, &device, &first_expected, 1200).is_ok());
    }

    device.replace_key(1300).unwrap();
    let rq = request(8, &bytes, &entries);
    let new_expected = expected(&device, &rq);
    let third = release(1500, &rq);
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
    let (bytes, entries) = (skeleton(vec![]), [word()]);
    let rq = request(7, &bytes, &entries);
    let prepared = device.prepare_request(1000, &rq).unwrap();
    let signed = device.sign(1000, prepared).unwrap();
    device.publish(1100, &next_policy());
    let expected = expected(&device, &rq);
    let old = verify(&signed, &device, &expected, 1100);
    assert_eq!(old, Err(v4::Refusal::Policy));
    let prepared = device.prepare_request(1100, &rq).unwrap();
    let signed = device.sign(1100, prepared).unwrap();
    assert!(verify(&signed, &device, &expected, 1100).is_ok());
}

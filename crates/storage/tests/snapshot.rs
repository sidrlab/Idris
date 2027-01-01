// SPDX-License-Identifier: MPL-2.0
//! docs/specs/signer.md «Выпуск»: what a release is computed from, and what is compared
//! with it at the signature.

mod common;

use common::{
    CTX, DELTA, EPS, FOREVER, TempDir, anchor, ev, package, pid, policy, rule, storage_policy,
};
use idris_codec::{Object, QuoteRequest, read_policy, write_policy};
use idris_core::{Digest, FacId, Lang, Op, PurpId, SubjId, TerrId, Time};
use idris_evidence_core::{Effect, PageRequest, RequestContext};
use idris_storage::{Error, Passage, ReleaseKeyRecord, Requested, Store, StoredRequest};

fn publish(store: &mut Store, t: u64, rev: &Object) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    tr.publish_policy(rev, EPS).unwrap();
    tr.commit().unwrap();
}

fn add_key(store: &mut Store, t: u64, public: [u8; 32]) -> ReleaseKeyRecord {
    let mut tr = store.begin(|| Time(t)).unwrap();
    let key_id = tr.add_release_key(&public).unwrap();
    tr.commit().unwrap();
    ReleaseKeyRecord { key_id, public }
}

fn rqid(n: u8) -> Digest {
    Digest([n; 32])
}

#[test]
fn snapshot_of_a_new_database_has_only_its_moment() {
    let dir = TempDir::new("snapshot-new");
    let mut store = Store::open(&dir.db()).unwrap();
    let snapshot = store.snapshot(|| Time(5), rqid(1)).unwrap();
    assert_eq!(snapshot.t, Time(5));
    assert_eq!(snapshot.policy, None);
    assert_eq!(snapshot.key, None);
    assert_eq!(snapshot.request, None);
}

#[test]
fn snapshot_has_the_request_asked_for_with_its_entry_and_the_anchors_of_its_revision() {
    let books = [
        package("a", b"pdf", "one text", &[(0, 3), (3, 8)]),
        package("b", b"pdf", "two text", &[(0, 8)]),
    ];
    let texts = [&books[0], &books[1]].map(|book| (book.rev(), FOREVER));
    let dir = TempDir::new("snapshot-anchors");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut policy = storage_policy(100, DELTA, &texts, &[]);
    let rules = (8..).zip(&books);
    policy.rules.extend(
        rules.map(|(rid, book)| rule(rid, Effect::Allow, Op::Acquisition, book.rev(), FOREVER)),
    );
    publish(&mut store, 100, &write_policy(&policy));
    for book in &books {
        store.import_package(|| Time(100), &CTX, book).unwrap();
    }
    // The last two ask for one place, and so for one Entry.
    let asked = [(0, 4, 4, true, 7), (1, 0, 3, false, 7), (1, 0, 3, true, 8)];
    let asked = asked.map(|(book, aoff, len, fb, loc)| {
        let book = &books[book];
        let rev = book.rev();
        let place = Passage { rev, aoff, len };
        let loc = Lang(loc);
        (book, StoredRequest { place, fb, loc })
    });
    let mut entries = vec![];
    for (n, (_, request)) in (1..).zip(&asked) {
        let StoredRequest { place, fb, loc } = request;
        let answer = store.request(|| Time(100), place, *fb, *loc, rqid(n));
        let Ok(Requested::Stored {
            rqid: number, ev, ..
        }) = answer
        else {
            panic!("{answer:?}");
        };
        assert_eq!(number, rqid(n));
        entries.push(ev);
    }
    assert_eq!(entries[1], entries[2]);

    for (n, ((book, request), ev)) in (1..).zip(asked.iter().zip(entries)) {
        let found = store.snapshot(|| Time(100), rqid(n)).unwrap().request;
        let found = found.unwrap();
        assert_eq!(found.request, *request);
        assert_eq!(found.entry.id, ev);
        assert_eq!(
            (found.entry.rev, found.entry.base),
            (book.rev(), request.place.aoff)
        );
        let mut anchors = book.anchors().to_vec();
        anchors.sort_by_key(|a| a.aid);
        assert_eq!(found.anchors, anchors);
        // A display reads the same in its transition.
        let tr = store.begin(|| Time(100)).unwrap();
        assert_eq!(tr.request_records(rqid(n)).unwrap(), Some(found));
    }
    let other = store.snapshot(|| Time(100), rqid(4)).unwrap();
    assert_eq!(other.request, None);
    assert!(other.policy.is_some());
    let tr = store.begin(|| Time(100)).unwrap();
    assert_eq!(tr.request_records(rqid(4)).unwrap(), None);
}

/// docs/specs/signer.md «Типы и байты»: what is signed and what V4 expects are made of it.
#[test]
fn quote_request_of_the_stored_one_is_for_its_place_and_the_user_of_the_key() {
    let book = package("a", b"pdf", "one text", &[(0, 8)]);
    let rev = book.rev();
    let dir = TempDir::new("snapshot-request");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut policy = storage_policy(100, DELTA, &[(rev, FOREVER)], &[]);
    policy
        .rules
        .push(rule(8, Effect::Allow, Op::Acquisition, rev, FOREVER));
    publish(&mut store, 100, &write_policy(&policy));
    store.import_package(|| Time(100), &CTX, &book).unwrap();
    let place = Passage {
        rev,
        aoff: 4,
        len: 3,
    };
    for (n, fb, loc) in [(1, true, Lang(7)), (2, false, Lang(8))] {
        let key = add_key(&mut store, 100, [n; 32]);
        let asked = store.request(|| Time(100), &place, fb, loc, rqid(n));
        let Ok(Requested::Stored { obj, .. }) = asked else {
            panic!("{asked:?}");
        };
        let snapshot = store.snapshot(|| Time(100), rqid(n)).unwrap();
        let expected = QuoteRequest {
            rqid: rqid(n),
            c: RequestContext {
                subj: SubjId(u64::from_be_bytes(key.key_id.0[..8].try_into().unwrap())),
                ter: TerrId(0),
                pur: PurpId(0),
                loc,
                sel: Some(rev),
            },
            rev,
            aoff: 4,
            len: 3,
            preq: Some(PageRequest {
                fac: FacId(obj.0),
                fallback: fb,
            }),
        };
        let records = snapshot.request.unwrap();
        assert_eq!(records.quote_request(rqid(n), &key), expected);
    }
}

#[test]
fn snapshot_has_the_current_policy_and_the_current_key() {
    let dir = TempDir::new("snapshot-current");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(100, &[], &[]));
    add_key(&mut store, 100, [1; 32]);
    let current = policy(200, &[(ev(1), 150)], &[(anchor(2), 160)]);
    publish(&mut store, 200, &current);
    let key = add_key(&mut store, 200, [2; 32]);

    let snapshot = store.snapshot(|| Time(300), rqid(1)).unwrap();
    assert_eq!(snapshot.policy, read_policy(&current.bytes));
    assert_eq!(snapshot.policy.unwrap().pid, pid(&current));
    assert_eq!(snapshot.key, Some(key));
}

#[test]
fn snapshot_before_the_watermark_is_refused_and_moves_nothing() {
    let dir = TempDir::new("snapshot-clock");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(100, &[], &[]));
    let behind = store.snapshot(|| Time(99), rqid(1));
    assert!(matches!(behind, Err(Error::ClockBehindWatermark)));
    for t in [Time(100), Time(500)] {
        assert_eq!(store.snapshot(|| t, rqid(1)).unwrap().t, t);
    }
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
}

#[test]
fn transition_reads_what_is_current_in_it() {
    let dir = TempDir::new("snapshot-transition");
    let mut store = Store::open(&dir.db()).unwrap();
    let mut tr = store.begin(|| Time(100)).unwrap();
    assert_eq!(tr.current_policy().unwrap(), None);
    assert_eq!(tr.current_release_key().unwrap(), None);
    let rev = policy(100, &[], &[]);
    tr.publish_policy(&rev, EPS).unwrap();
    let key_id = tr.add_release_key(&[1; 32]).unwrap();
    let public = [1; 32];
    assert_eq!(tr.current_policy().unwrap().unwrap().pid, pid(&rev));
    assert_eq!(
        tr.current_release_key().unwrap(),
        Some(ReleaseKeyRecord { key_id, public })
    );
    drop(tr);
    assert_eq!(store.current_policy().unwrap(), None);
    assert_eq!(store.current_release_key().unwrap(), None);
}

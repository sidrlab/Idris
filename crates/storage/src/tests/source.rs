// SPDX-License-Identifier: MPL-2.0
//! What a display reads of its source: the texts that are stored, and in a transition the
//! text, its Anchors, Cur and the manifest with its attribution.

use idris_evidence_core::Policy;
use idris_package::Package;

use super::common::{CTX, DELTA, EPS, FOREVER, TempDir, anchor, package, rev, storage_policy};
use super::content::{damage, import, publish};
use crate::*;

/// Another version of the package `name` for each name: the same text and PDF.
fn version(name: &str) -> Package {
    package(name, b"pdf", "one two", &[(0, 3), (4, 7)])
}

/// Π from 100 on that allows storage of `books`, and revokes them all at 200.
fn policy(books: &[&Package]) -> Policy {
    let texts: Vec<_> = books.iter().map(|b| (b.rev(), FOREVER)).collect();
    let revoked: Vec<_> = books.iter().map(|b| (b.rev(), 200)).collect();
    storage_policy(100, DELTA, &texts, &revoked)
}

#[test]
fn stored_texts_are_listed_by_their_addresses_until_the_cleanup() {
    let dir = TempDir::new("source-list");
    let mut store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.text_revisions().unwrap(), []);

    let books = ["a", "b", "c"].map(|text| package("book", b"pdf", text, &[(0, 1)]));
    publish(&mut store, 100, &policy(&books.each_ref()));
    for book in &books {
        import(&mut store, 100, book).unwrap();
    }
    let mut revs = books.map(|book| book.rev());
    revs.sort_by_key(|rev| rev.0.0);
    assert_eq!(store.text_revisions().unwrap(), revs);

    store.cleanup(|| Time(200), &CTX).unwrap();
    assert_eq!(store.text_revisions().unwrap(), []);
}

#[test]
fn transition_tells_whether_a_text_is_stored_and_its_anchors_outlive_it() {
    let dir = TempDir::new("source-text");
    let book = version("a");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(&[&book]));
    import(&mut store, 100, &book).unwrap();
    let anchors = store.anchors(book.rev()).unwrap();
    assert_eq!(anchors.len(), 2);

    for (t, stored) in [(199, true), (200, false)] {
        store.cleanup(|| Time(t), &CTX).unwrap();
        let tr = store.begin(|| Time(t)).unwrap();
        assert_eq!(tr.has_text_revision(book.rev()).unwrap(), stored, "{t}");
        assert_eq!(tr.anchors(book.rev()).unwrap(), anchors, "{t}");
        assert!(!tr.has_text_revision(rev(1)).unwrap());
        assert_eq!(tr.anchors(rev(1)).unwrap(), []);
    }
}

#[test]
fn transition_reads_cur_whole_with_what_is_published_in_it() {
    let dir = TempDir::new("source-policy");
    let mut store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.begin(|| Time(1)).unwrap().policy().unwrap(), None);

    publish(&mut store, 100, &policy(&[&version("a")]));
    let mut next = storage_policy(101, DELTA, &[], &[]);
    next.rva = vec![(anchor(1), Time(300))];
    let object = idris_codec::write_policy(&next);
    next.pid.0 = object.address;
    let mut tr = store.begin(|| Time(101)).unwrap();
    tr.publish_policy(&object, EPS).unwrap();
    assert_eq!(tr.policy().unwrap(), Some(next));
}

#[test]
fn manifest_of_a_text_is_that_of_the_last_package_that_was_new() {
    let dir = TempDir::new("source-manifest");
    let (first, second) = (version("first"), version("second"));
    assert_eq!(first.rev(), second.rev());
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(&[&first]));
    let last = |store: &mut Store| {
        let tr = store.begin(|| Time(100)).unwrap();
        tr.last_manifest(first.rev()).unwrap()
    };
    assert_eq!(last(&mut store), None);
    // The third import finds everything there.
    for (book, expected) in [(&first, &first), (&second, &second), (&first, &second)] {
        import(&mut store, 100, book).unwrap();
        assert_eq!(last(&mut store).unwrap(), expected.manifest());
    }

    // Provenance of another kind is not that of a package.
    let mut tr = store.begin(|| Time(100)).unwrap();
    let acquired = Provenance {
        obj: first.rev().0,
        kind: ObjectKind::TextRevision,
        method: Method::Acquisition,
        source: first.digest(),
    };
    tr.record_provenance(&acquired).unwrap();
    tr.commit().unwrap();
    assert_eq!(last(&mut store).unwrap(), second.manifest());
}

#[test]
fn damaged_manifest_is_not_read() {
    let dir = TempDir::new("source-damaged");
    let book = version("a");
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(&[&book]));
    import(&mut store, 100, &book).unwrap();
    damage(&store, "package_manifest", "body = x'00'");
    let tr = store.begin(|| Time(100)).unwrap();
    let answer = tr.last_manifest(book.rev());
    assert!(
        matches!(answer, Err(Error::Corrupt("package manifest"))),
        "{answer:?}"
    );
}

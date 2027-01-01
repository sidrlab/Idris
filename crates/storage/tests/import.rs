// SPDX-License-Identifier: MPL-2.0
//! The import of a book package against docs/specs/book-package.md «Импорт» and its
//! examples. What needs damaged bytes or a stopped process is in src/tests/content.rs.

mod common;

use common::{
    CTX, DELTA, EPS, FOREVER, TempDir, package, package_with_label, pair, pair_with_a_wrong_page,
    pid, storage_policy, with_rules,
};
use idris_codec::{N_MAX, SCHEMA, write_policy};
use idris_core::{
    Context, Digest, EvId, Lang, Op, OriginId, PageIdx, PropId, PurpId, Time, UnitId,
};
use idris_evidence_core::{
    Effect, Entry, Graphemes, Manifest, PageRequest, PageState, Pat, Policy, PolicyDecision,
    QuoteItem, QuoteRefusal, ReleaseItem, ReleaseUnit, RequestContext, Rule, Skeleton,
    SkeletonItem, gate_a,
};
use idris_package::{Package, first_policy};
use idris_storage::{
    AuditEvent, Decision, DecisionId, Error, Execution, Import, Method, ObjectKind, Provenance,
    Shown, Store, TextRevision,
};

fn publish(store: &mut Store, t: u64, policy: &Policy) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    tr.publish_policy(&write_policy(policy), EPS).unwrap();
    tr.commit().unwrap();
}

/// A new database where Π with iss 100 allows storage of `packages` for good.
fn allowing(dir: &TempDir, packages: &[&Package]) -> Store {
    let mut store = Store::open(&dir.db()).unwrap();
    let texts: Vec<_> = packages.iter().map(|p| (p.rev(), FOREVER)).collect();
    publish(&mut store, 100, &storage_policy(100, DELTA, &texts, &[]));
    store
}

fn import(store: &mut Store, t: u64, package: &Package) -> Result<Import, Error> {
    store.import_package(|| Time(t), &CTX, package)
}

/// The addresses of the objects of `package` with their kinds: the text, the PDF, the Anchors.
fn objects(package: &Package) -> Vec<(ObjectKind, Digest)> {
    let mut objects = vec![
        (ObjectKind::TextRevision, package.rev().0),
        (ObjectKind::FacsimileRevision, package.fac().0),
    ];
    objects.extend(
        package
            .anchors()
            .iter()
            .map(|a| (ObjectKind::Anchor, a.aid.0)),
    );
    objects
}

/// The whole package is in the store.
#[track_caller]
fn assert_stored(store: &Store, package: &Package) {
    let (obj, text) = (package.obj(), package.text().to_owned());
    assert_eq!(
        store.text_revision(package.rev()).unwrap(),
        Some(TextRevision { obj, text })
    );
    let pdf = store.facsimile_revision(package.fac()).unwrap();
    assert!(pdf.as_deref() == Some(package.pdf()));
    let manifest = store.package_manifest(package.digest()).unwrap();
    assert!(manifest.as_deref() == Some(package.manifest()));
    let stored = store.anchors(package.rev()).unwrap();
    assert!(package.anchors().iter().all(|a| stored.contains(a)));
}

/// Nothing of the package is in the store.
#[track_caller]
fn assert_absent(store: &Store, package: &Package) {
    assert_eq!(store.text_revision(package.rev()).unwrap(), None);
    assert_eq!(store.facsimile_revision(package.fac()).unwrap(), None);
    assert_eq!(store.package_manifest(package.digest()).unwrap(), None);
    assert_eq!(store.anchors(package.rev()).unwrap(), []);
    for (_, obj) in objects(package) {
        assert_eq!(store.provenance(obj).unwrap(), []);
    }
}

#[test]
fn pair_is_imported_under_its_first_policy() {
    let dir = TempDir::new("import-pair");
    let mut store = Store::open(&dir.db()).unwrap();
    let pair = pair();
    let policy = first_policy(&pair, Time(100)).unwrap();
    publish(&mut store, 100, &policy);
    assert_eq!(import(&mut store, 200, &pair).unwrap(), Import::Imported);

    assert_stored(&store, &pair);
    let mut anchors = pair.anchors().to_vec();
    anchors.sort_by_key(|a| a.aid);
    assert_eq!(anchors.len(), 27);
    assert_eq!(store.anchors(pair.rev()).unwrap(), anchors);

    let objects = objects(&pair);
    assert_eq!(objects.len(), 29);
    for (kind, obj) in objects {
        let records = store.provenance(obj).unwrap();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].t, Time(200));
        assert_eq!(
            records[0].provenance,
            Provenance {
                obj,
                kind,
                method: Method::PackageImport,
                source: pair.digest(),
            }
        );
    }

    let log = store.audit_records().unwrap();
    let decision = DecisionId(2);
    let (op, obj, ppid) = (Op::Storage, pair.rev(), policy.pid);
    assert_eq!(log.len(), 3);
    assert_eq!(
        log[1].event,
        AuditEvent::Decide {
            id: decision,
            decision: Decision {
                op,
                ctx: CTX,
                obj,
                ppid,
                outcome: PolicyDecision::Allow,
                lease: Time(100 + policy.delta),
            },
        }
    );
    assert_eq!(
        log[2].event,
        AuditEvent::Exec(Execution {
            decision,
            ctx: CTX,
            op,
            obj,
            ppid,
            shown: Shown::Object,
        })
    );
}

/// Even when Π has ended: nothing is written, so nothing is decided.
#[test]
fn package_that_is_stored_is_present_and_adds_no_record() {
    let dir = TempDir::new("import-again");
    let pair = pair();
    let mut store = allowing(&dir, &[&pair]);
    import(&mut store, 200, &pair).unwrap();
    let log = store.audit_records().unwrap();
    for t in [200, 100 * DELTA] {
        assert_eq!(import(&mut store, t, &pair).unwrap(), Import::Present);
    }
    assert_eq!(store.audit_records().unwrap(), log);
    for (_, obj) in objects(&pair) {
        assert_eq!(store.provenance(obj).unwrap().len(), 1);
    }
}

#[test]
fn next_version_of_a_package_adds_what_is_new_in_it() {
    let dir = TempDir::new("import-version");
    let (wrong, right) = (pair_with_a_wrong_page(), pair());
    let mut store = allowing(&dir, &[&right]);
    import(&mut store, 200, &wrong).unwrap();
    assert_eq!(import(&mut store, 300, &right).unwrap(), Import::Imported);

    assert_stored(&store, &wrong);
    assert_stored(&store, &right);
    assert_eq!(store.anchors(right.rev()).unwrap().len(), 28);
    let shared = |obj| objects(&wrong).iter().any(|(_, o)| *o == obj);
    let mut once = 0;
    for (_, obj) in objects(&right) {
        let records = store.provenance(obj).unwrap();
        let last = records.last().unwrap();
        assert_eq!(
            (last.provenance.source, last.t),
            (right.digest(), Time(300))
        );
        assert_eq!(records.len(), 1 + usize::from(shared(obj)));
        once += usize::from(records.len() == 1);
    }
    assert_eq!(once, 1);
    assert_eq!(import(&mut store, 400, &wrong).unwrap(), Import::Present);
}

/// A manifest alone is new too, and then Cur has to allow the text again.
#[test]
fn new_manifest_of_the_same_objects_needs_a_decision() {
    let dir = TempDir::new("import-manifest");
    let book = |name| package(name, b"pdf", "text", &[(0, 4)]);
    let mut store = allowing(&dir, &[&book("a")]);
    import(&mut store, 200, &book("a")).unwrap();
    let ended = 100 + DELTA;
    assert!(matches!(
        import(&mut store, ended, &book("b")),
        Err(Error::NotFresh)
    ));
    let answer = import(&mut store, ended - 1, &book("b")).unwrap();
    assert_eq!(answer, Import::Imported);
    assert_stored(&store, &book("b"));
}

#[test]
fn import_without_a_policy_in_force_is_an_error_and_leaves_nothing() {
    let book = package("a", b"pdf", "text", &[(0, 4)]);
    let dir = TempDir::new("import-no-policy");
    let mut store = Store::open(&dir.db()).unwrap();
    assert!(matches!(
        import(&mut store, 50, &book),
        Err(Error::NoPolicy)
    ));
    assert_eq!(store.watermark().unwrap(), None);
    // Published at 50, in force in [100, 100 + Δ).
    let policy = storage_policy(100, DELTA, &[(book.rev(), FOREVER)], &[]);
    publish(&mut store, 50, &policy);
    for t in [99, 100 + DELTA] {
        assert!(matches!(import(&mut store, t, &book), Err(Error::NotFresh)));
        assert_absent(&store, &book);
        assert_eq!(store.watermark().unwrap(), Some(Time(50)));
        assert_eq!(store.audit_records().unwrap().len(), 1);
    }
    assert_eq!(import(&mut store, 100, &book).unwrap(), Import::Imported);
    assert!(matches!(
        import(&mut store, 99, &book),
        Err(Error::ClockBehindWatermark)
    ));
}

#[test]
fn import_that_cur_does_not_allow_leaves_only_the_decision() {
    let book = package("a", b"pdf", "text", &[(0, 4)]);
    let other = package("a", b"pdf", "other text", &[(0, 4)]);
    let allow = |rev| storage_policy(100, DELTA, &[(rev, FOREVER)], &[]);
    let mut deny = allow(book.rev());
    deny.rules.push(Rule {
        rid: idris_core::RuleId(2),
        eff: Effect::Deny,
        ..deny.rules[0].clone()
    });
    let revoked = storage_policy(100, DELTA, &[(book.rev(), FOREVER)], &[(book.rev(), 200)]);
    let mut elsewhere = allow(book.rev());
    elsewhere.rules[0].pur = Pat::OneOf(vec![PurpId(1)]);
    for (policy, outcome) in [
        (with_rules(100, DELTA, vec![]), PolicyDecision::Unknown),
        (allow(other.rev()), PolicyDecision::Unknown),
        (elsewhere, PolicyDecision::Unknown),
        (deny, PolicyDecision::DenyRule),
        (revoked, PolicyDecision::DenyRevoked),
    ] {
        let dir = TempDir::new("import-refused");
        let mut store = Store::open(&dir.db()).unwrap();
        publish(&mut store, 100, &policy);
        let answer = import(&mut store, 200, &book).unwrap();
        assert_eq!(answer, Import::Refused(outcome));
        assert_absent(&store, &book);
        assert_eq!(store.watermark().unwrap(), Some(Time(200)));
        let log = store.audit_records().unwrap();
        assert_eq!(log.len(), 2);
        let AuditEvent::Decide { decision, .. } = log[1].event else {
            panic!("{:?}", log[1]);
        };
        assert_eq!((decision.obj, decision.outcome), (book.rev(), outcome));
        assert_eq!(decision.ppid, pid(&write_policy(&policy)));
    }
}

#[test]
fn context_of_the_import_is_the_one_that_is_decided() {
    let book = package("a", b"pdf", "text", &[(0, 4)]);
    let dir = TempDir::new("import-context");
    let mut policy = storage_policy(100, DELTA, &[(book.rev(), FOREVER)], &[]);
    policy.rules[0].pur = Pat::OneOf(vec![PurpId(1)]);
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy);
    let ctx = Context {
        pur: PurpId(1),
        ..CTX
    };
    let answer = store.import_package(|| Time(200), &ctx, &book).unwrap();
    assert_eq!(answer, Import::Imported);
}

/// The quotes here are whole pages, so where the clusters end does not matter.
struct EveryPlace;

impl Graphemes for EveryPlace {
    fn boundary(&self, _: &[char], _: bool, _: bool, _: usize) -> Option<bool> {
        Some(true)
    }
}

/// The page of a quote of the whole page 12 of the pair, counted from 0, as the gate answers
/// at `t` by Cur and the Anchors of the store.
fn page_of_the_quote(store: &mut Store, t: u64, pair: &Package) -> Result<PageIdx, QuoteRefusal> {
    // No request has this number: the quote here is not cut by the store.
    let snapshot = store.snapshot(|| Time(t), Digest([0; 32])).unwrap();
    let policy = snapshot.policy.unwrap();
    let anchors = store.anchors(pair.rev()).unwrap();
    let right = &pair.anchors()[9];
    assert_eq!((right.off, right.len, right.page), (4521, 590, PageIdx(11)));
    let text = pair.text().chars();
    let entry = Entry {
        id: EvId(Digest([1; 32])),
        rev: pair.rev(),
        rlen: None,
        obj: pair.obj(),
        base: right.off,
        txt: text.skip(4521).take(590).collect(),
        cl: vec![],
        cr: vec![],
        att: vec![],
        orig: OriginId(Digest([2; 32])),
    };
    let quote = QuoteItem {
        pid: PropId(1),
        ev: entry.id,
        off: 0,
        len: right.len,
        preq: Some(PageRequest {
            fac: pair.fac(),
            fallback: false,
        }),
    };
    let m = Manifest {
        schema: SCHEMA,
        entries: vec![entry],
        anchors,
    };
    let c = RequestContext {
        subj: CTX.subj,
        ter: CTX.ter,
        pur: CTX.pur,
        loc: Lang(0),
        sel: None,
    };
    let sk = Skeleton {
        uid: UnitId(1),
        items: vec![SkeletonItem::Quote(quote)],
    };
    let kid = Digest([3; 32]);
    let unit = gate_a(&EveryPlace, N_MAX, kid, &m, &policy, &c, Time(t), Some(&sk));
    let ReleaseUnit::Released { items, .. } = unit else {
        panic!("{unit:?}");
    };
    let [ReleaseItem::Quote { decision, .. }] = &items[..] else {
        panic!("{items:?}");
    };
    decision.clone().map(|quote| match quote.page {
        PageState::Verified { pages, .. } if pages.len() == 1 => pages[0],
        other => panic!("{other:?}"),
    })
}

/// F-014 and «Ошибка в странице» of the examples: the page 12 is tied to the page 13, and one
/// line of `rva` takes this Anchor back on every installation, whenever it was imported.
#[test]
fn one_revocation_reaches_the_anchor_on_every_installation() {
    let (wrong, right) = (pair_with_a_wrong_page(), pair());
    let (twelfth, thirteenth) = (Ok(PageIdx(11)), Ok(PageIdx(12)));
    let refused = Err(QuoteRefusal::UnverifiedPage);
    let mut revoking = first_policy(&right, Time(1000)).unwrap();
    revoking.rva.push((wrong.anchors()[9].aid, Time(1000)));
    for t in [200, 900] {
        for corrected_before in [false, true] {
            let dir = TempDir::new("import-wrong-page");
            let mut store = Store::open(&dir.db()).unwrap();
            publish(&mut store, 100, &first_policy(&right, Time(100)).unwrap());
            import(&mut store, t, &wrong).unwrap();
            assert_eq!(page_of_the_quote(&mut store, t, &right), thirteenth);
            if corrected_before {
                // Without the revocation the two Anchors dispute the page.
                import(&mut store, t, &right).unwrap();
                assert_eq!(page_of_the_quote(&mut store, t, &right), refused);
            }
            publish(&mut store, 1000, &revoking);
            let revoked = if corrected_before { twelfth } else { refused };
            assert_eq!(page_of_the_quote(&mut store, 1000, &right), revoked);
            import(&mut store, 1001, &right).unwrap();
            assert_eq!(page_of_the_quote(&mut store, 1001, &right), twelfth);
        }
    }
}

#[test]
fn anchor_that_cur_has_revoked_is_stored_like_the_others() {
    let dir = TempDir::new("import-revoked-anchor");
    let pair = pair();
    let mut store = Store::open(&dir.db()).unwrap();
    let mut policy = storage_policy(100, DELTA, &[(pair.rev(), FOREVER)], &[]);
    policy.rva.push((pair.anchors()[9].aid, Time(100)));
    publish(&mut store, 100, &policy);
    assert_eq!(import(&mut store, 200, &pair).unwrap(), Import::Imported);
    assert_eq!(store.anchors(pair.rev()).unwrap().len(), 27);
}

/// `count` ranges of one scalar from `start` on.
fn ones(start: u64, count: u64) -> Vec<(u64, u64)> {
    (start..start + count).map(|at| (at, at + 1)).collect()
}

fn long_text(scalars: usize) -> String {
    "ا".repeat(scalars)
}

/// docs/specs/evidence-core.md «Пределы записей»: at most 100 Anchors of one facsimile meet
/// a stretch of 10 000 scalars.
#[test]
fn package_with_too_many_anchors_in_one_place_is_refused_whole() {
    // The first Anchor ends at 5, so the stretch from its last scalar is [4, 10 004). It
    // meets the first and the last Anchor only in part, and it starts on no round number.
    let around = |shift: u64, last: u64| -> Vec<(u64, u64)> {
        let mut spans = vec![(shift, shift + 5)];
        spans.extend(ones(shift + 5000, 99));
        spans.push((shift + last, shift + last + 7));
        spans
    };
    // The same place after three Anchors that are far away from it.
    let later = |last| [ones(0, 3), around(30_000, last)].concat();
    for (scalars, spans, fits) in [
        (10_000, ones(0, 100), true),
        (10_000, ones(0, 101), false),
        (5000, ones(0, 101), false),
        (101, ones(0, 101), false),
        (50_000, around(0, 10_004), true),
        (50_000, around(0, 10_003), false),
        (50_000, later(10_004), true),
        (50_000, later(10_003), false),
        // Many Anchors in all, but nowhere more than 100.
        (50_000, [ones(0, 100), ones(20_000, 100)].concat(), true),
    ] {
        let dir = TempDir::new("import-limit");
        let what = format!("{scalars} scalars, {} Anchors", spans.len());
        let book = package("a", b"pdf", &long_text(scalars), &spans);
        let mut store = allowing(&dir, &[&book]);
        match import(&mut store, 200, &book) {
            Ok(Import::Imported) if fits => assert_stored(&store, &book),
            Err(Error::AnchorLimit) if !fits => {
                assert_absent(&store, &book);
                assert_eq!(store.watermark().unwrap(), Some(Time(100)));
                assert_eq!(store.audit_records().unwrap().len(), 1);
            }
            other => panic!("{what}: {other:?}"),
        }
    }
}

/// The Anchors of the earlier versions count, the revoked ones too; those of another PDF do
/// not.
#[test]
fn limit_counts_the_stored_anchors_of_the_same_facsimile() {
    let text = long_text(5000);
    let first = package("a", b"pdf", &text, &ones(0, 100));
    let more = package_with_label("b", b"pdf", &text, &[(300, 301)], "2");
    let elsewhere = package("a", b"another pdf", &text, &ones(0, 100));
    let dir = TempDir::new("import-limit-stored");
    let mut store = Store::open(&dir.db()).unwrap();
    let texts = [(first.rev(), FOREVER), (elsewhere.rev(), FOREVER)];
    let mut policy = storage_policy(100, DELTA, &texts, &[]);
    policy.rva.push((first.anchors()[0].aid, Time(100)));
    publish(&mut store, 100, &policy);
    assert_eq!(import(&mut store, 200, &first).unwrap(), Import::Imported);
    assert!(matches!(
        import(&mut store, 300, &more),
        Err(Error::AnchorLimit)
    ));
    assert_eq!(store.anchors(first.rev()).unwrap().len(), 100);
    assert_eq!(store.package_manifest(more.digest()).unwrap(), None);
    assert_eq!(
        import(&mut store, 300, &elsewhere).unwrap(),
        Import::Imported
    );
}

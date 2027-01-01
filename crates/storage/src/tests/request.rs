// SPDX-License-Identifier: MPL-2.0
//! The request of a place and its Entry (docs/specs/quote-path.md «Запрос и Entry»): what is
//! cut, what is refused, what the schema of the migration 0004 keeps.

use idris_codec::{Origin, OriginKind, OriginMethod, write_entry, write_origin};
use idris_core::{Context, Digest, EvId, Lang, Op, PurpId, RevId, SubjId, TerrId};
use idris_evidence_core::{
    Effect, Entry, Graphemes, Manifest, Policy, PolicyDecision, ReleaseUnit, RequestContext,
    Skeleton, gate_a,
};
use idris_graphemes::Unicode18;
use idris_package::Package;

use super::common::{
    CTX, DELTA, FOREVER, TempDir, leaves_a_trace, package, pair, rule, storage_policy,
};
use super::content::{at, blob, damage, import, publish};
use super::{raw, refused_by, refuses_values};
use crate::entry::read_entry_of;
use crate::*;

pub(super) const RUSSIAN: Lang = Lang(1);
const KEY: [u8; 32] = [5; 32];

/// Π from `iss` on with storage of `book` for ever, and acquisition by `eff`, if any.
pub(super) fn policy(iss: u64, book: &Package, eff: Option<Effect>) -> Policy {
    let mut policy = storage_policy(iss, DELTA, &[(book.rev(), FOREVER)], &[]);
    let acquisition = eff.map(|eff| rule(2, eff, Op::Acquisition, book.rev(), FOREVER));
    policy.rules.extend(acquisition);
    policy
}

/// A database with `book`, imported at 100, and a key.
pub(super) fn store_with(dir: &TempDir, book: &Package) -> Store {
    let mut store = Store::open(&dir.db()).unwrap();
    publish(&mut store, 100, &policy(100, book, Some(Effect::Allow)));
    assert_eq!(import(&mut store, 100, book).unwrap(), Import::Imported);
    add_key(&mut store, 100, KEY);
    store
}

pub(super) fn add_key(store: &mut Store, t: u64, public: [u8; 32]) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    tr.add_release_key(&public).unwrap();
    tr.commit().unwrap();
}

pub(super) fn text(text: &str) -> Package {
    package("a", b"pdf", text, &[(0, 1)])
}

pub(super) fn place(book: &Package, aoff: u64, len: u64) -> Passage {
    let rev = book.rev();
    Passage { rev, aoff, len }
}

pub(super) fn rqid(n: u8) -> Digest {
    Digest([n; 32])
}

/// The request of `place` with the page demanded.
fn request(store: &mut Store, t: u64, place: Passage, n: u8) -> Result<Requested, Error> {
    store.request(|| Time(t), &place, false, RUSSIAN, rqid(n))
}

/// The Entry of `place`, made by its first request.
pub(super) fn acquired(store: &mut Store, place: Passage, n: u8) -> Entry {
    let answer = request(store, 100, place, n).unwrap();
    let entry = read_entry_of(&store.conn, &place).unwrap().unwrap();
    assert_eq!(answer, stored(n, &entry));
    entry
}

/// The answer that the request `n` is stored and its place has `entry`.
fn stored(n: u8, entry: &Entry) -> Requested {
    Requested::Stored {
        rqid: rqid(n),
        ev: entry.id,
        obj: entry.obj,
    }
}

pub(super) fn count(store: &Store, table: &str) -> i64 {
    let sql = format!("SELECT count(*) FROM {table}");
    store.conn.query_row(&sql, [], |r| r.get(0)).unwrap()
}

#[test]
fn new_place_gets_a_decision_an_entry_its_provenance_and_a_request() {
    let dir = TempDir::new("request-new");
    let pair = pair();
    let mut store = store_with(&dir, &pair);
    let before = store.audit_records().unwrap().len();
    let entry = acquired(&mut store, place(&pair, 83, 30), 1);

    let scalars: Vec<char> = pair.text().chars().collect();
    assert_eq!(entry.txt, scalars[83..113]);
    assert_eq!(entry.cl, scalars[67..83]);
    assert_eq!(entry.cr, scalars[113..129]);
    assert_eq!((entry.base, entry.rlen), (83, Some(11_097)));
    assert_eq!((entry.rev, entry.obj), (pair.rev(), pair.obj()));
    assert!(entry.att.is_empty());

    let log = store.audit_records().unwrap();
    let [decide, exec] = &log[before..] else {
        panic!("{log:?}");
    };
    let AuditEvent::Decide { id, decision } = decide.event else {
        panic!("{decide:?}");
    };
    let ctx = Context {
        subj: SubjId(u64::from_be_bytes(
            idris_codec::release_key_id(&KEY).0[..8].try_into().unwrap(),
        )),
        ..CTX
    };
    assert_eq!((decision.op, decision.ctx), (Op::Acquisition, ctx));
    assert_eq!(
        exec.event,
        AuditEvent::Exec(Execution {
            decision: id,
            ctx,
            op: Op::Acquisition,
            obj: pair.rev(),
            ppid: decision.ppid,
            shown: Shown::Range { off: 83, len: 30 },
        })
    );
    let origin = Origin {
        kind: OriginKind::Entry,
        method: OriginMethod::Acquisition {
            run: exec.seq,
            core: env!("CARGO_PKG_VERSION").chars().collect(),
            t: Time(100),
        },
        source: pair.rev().0,
    };
    assert_eq!(entry.orig.0, write_origin(&origin).address);
    let provenance = store.provenance(entry.id.0).unwrap();
    assert_eq!(provenance.len(), 1);
    assert_eq!(
        provenance[0].provenance,
        Provenance {
            obj: entry.id.0,
            kind: ObjectKind::Entry,
            method: Method::Acquisition,
            source: pair.rev().0,
        }
    );
}

/// Nor is Π asked: the right to quote is for the gate.
#[test]
fn stored_request_is_given_again_whatever_the_policy_says_now() {
    let dir = TempDir::new("request-again");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    let entry = acquired(&mut store, place(&book, 0, 3), 1);
    publish(&mut store, 200, &policy(200, &book, Some(Effect::Deny)));
    let log = store.audit_records().unwrap();
    for t in [200, 200 + DELTA] {
        let answer = request(&mut store, t, place(&book, 0, 3), 2).unwrap();
        assert_eq!(answer, stored(1, &entry));
        assert_eq!(store.watermark().unwrap(), Some(Time(t)));
    }
    assert_eq!(store.audit_records().unwrap(), log);
}

/// Another answer about the page or another language is another request, but the Entry is the
/// same, and Π is not asked.
#[test]
fn another_request_of_the_place_takes_its_entry() {
    let dir = TempDir::new("request-another");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    let here = place(&book, 0, 3);
    let entry = acquired(&mut store, here, 1);
    let log = store.audit_records().unwrap();
    let late = || Time(100 + DELTA);
    for (n, fb, loc) in [
        (2, true, RUSSIAN),
        (3, false, Lang(1 << 63)),
        (4, true, Lang(0)),
    ] {
        for again in [n, 9] {
            let answer = store.request(late, &here, fb, loc, rqid(again)).unwrap();
            assert_eq!(answer, stored(n, &entry));
        }
    }
    assert_eq!(store.audit_records().unwrap(), log);
    assert_eq!(
        (count(&store, "entry"), count(&store, "quote_request")),
        (1, 4)
    );
}

#[test]
fn number_of_a_request_is_not_given_to_another_one() {
    let dir = TempDir::new("request-rqid");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    acquired(&mut store, place(&book, 0, 3), 1);
    let log = store.audit_records().unwrap();
    let answer = request(&mut store, 100, place(&book, 4, 3), 1);
    assert!(matches!(answer, Err(Error::Refused("append-only record"))));
    assert_eq!(store.audit_records().unwrap(), log);
    assert_eq!(count(&store, "entry"), 1);
}

#[test]
fn context_stops_at_the_ends_of_the_text() {
    let dir = TempDir::new("request-ends");
    let book = text("0123456789 0123456789 0123456789");
    let mut store = store_with(&dir, &book);
    let sizes = |e: Entry| (e.cl.len(), e.txt.len(), e.cr.len());
    for (n, aoff, len, expected) in [
        (1, 0, 10, (0, 10, 16)),
        (2, 22, 10, (16, 10, 0)),
        (3, 0, 32, (0, 32, 0)),
        (4, 11, 10, (11, 10, 11)),
    ] {
        let entry = acquired(&mut store, place(&book, aoff, len), n);
        assert_eq!(sizes(entry), expected, "{aoff} + {len}");
    }
}

/// The refusals come in the order that [`Store::request`] names, and none of these leaves a
/// trace: neither a record nor a new watermark.
#[test]
fn place_that_cannot_be_quoted_is_refused_without_a_record() {
    let dir = TempDir::new("request-refused");
    let book = text("ab e\u{301} cd");
    let mut store = store_with(&dir, &book);
    let log = store.audit_records().unwrap();
    let ended = 100 + DELTA;
    for t in [101, ended] {
        for (aoff, len) in [
            (0, 0),
            (8, 0),
            (0, 9),
            (8, 1),
            (9, 1),
            // Between the letter and its mark.
            (3, 1),
            (4, 2),
            (u64::MAX, 1),
            (1, u64::MAX),
            (1 << 63, 1),
        ] {
            let answer = request(&mut store, t, place(&book, aoff, len), 1).unwrap();
            assert_eq!(answer, Requested::BadPlace, "{aoff} + {len}");
        }
        for len in [0, 1] {
            let elsewhere = Passage {
                rev: RevId(Digest([7; 32])),
                aoff: 0,
                len,
            };
            let answer = request(&mut store, t, elsewhere, 1).unwrap();
            assert_eq!(answer, Requested::Missing);
        }
    }
    let answer = request(&mut store, ended, place(&book, 3, 2), 1);
    assert!(matches!(answer, Err(Error::NotFresh)), "{answer:?}");
    let answer = request(&mut store, 99, place(&book, 3, 2), 1);
    assert!(matches!(answer, Err(Error::ClockBehindWatermark)));
    assert_eq!(store.watermark().unwrap(), Some(Time(100)));
    assert_eq!(store.audit_records().unwrap(), log);
    acquired(&mut store, place(&book, 3, 2), 1);
}

#[test]
fn acquisition_that_cur_does_not_allow_leaves_only_the_decision() {
    let dir = TempDir::new("request-denied");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    let mut revoked = policy(400, &book, Some(Effect::Allow));
    revoked.rvo = vec![(book.rev(), Time(400))];
    for (policy, outcome) in [
        (
            policy(200, &book, Some(Effect::Deny)),
            PolicyDecision::DenyRule,
        ),
        (policy(300, &book, None), PolicyDecision::Unknown),
        (revoked, PolicyDecision::DenyRevoked),
    ] {
        let t = policy.iss.0;
        publish(&mut store, t, &policy);
        let before = store.audit_records().unwrap().len();
        let answer = request(&mut store, t, place(&book, 0, 3), 1).unwrap();
        assert_eq!(answer, Requested::Refused(outcome));
        let log = store.audit_records().unwrap();
        assert_eq!(log.len(), before + 1);
        assert!(matches!(
            log[before].event,
            AuditEvent::Decide { decision, .. } if decision.outcome == outcome
        ));
        assert_eq!(
            (count(&store, "entry"), count(&store, "quote_request")),
            (0, 0)
        );
    }
}

/// docs/specs/evidence-core.md «Пределы записей»: the window is at most 10 000 scalars.
#[test]
fn context_is_left_out_where_the_window_would_be_too_long() {
    let dir = TempDir::new("request-window");
    let book = text(&"a".repeat(10_100));
    let mut store = store_with(&dir, &book);
    for (n, len, context) in [(1, 9_968, 16), (2, 9_969, 0), (3, 10_000, 0)] {
        let entry = acquired(&mut store, place(&book, 50, len), n);
        assert_eq!(
            (entry.cl.len(), entry.cr.len()),
            (context, context),
            "{len}"
        );
    }
    let answer = request(&mut store, 100, place(&book, 50, 10_001), 4).unwrap();
    assert_eq!(answer, Requested::BadPlace);
}

/// At most 8 scalars of flags in a row.
#[test]
fn context_is_left_out_where_it_would_make_a_long_run_of_flags() {
    let dir = TempDir::new("request-flags");
    let flags = "🇪🇬".repeat(10);
    let book = text(&format!("ab{flags}{}{} e", "c".repeat(16), "🇪🇬".repeat(4)));
    let mut store = store_with(&dir, &book);
    let entry = acquired(&mut store, place(&book, 2, 8), 1);
    assert_eq!((entry.cl.len(), entry.cr.len()), (0, 0));
    // Without the context the window decides at none of these.
    assert_eq!(entry.att, [2, 4, 6, 8, 10]);
    let answer = request(&mut store, 100, place(&book, 2, 10), 2).unwrap();
    assert_eq!(answer, Requested::BadPlace);
    // Eight in a row are not too many; the letters do not count.
    let entry = acquired(&mut store, place(&book, 38, 8), 2);
    assert_eq!((entry.cl.len(), entry.cr.len()), (16, 2));
    assert!(entry.att.is_empty());
}

/// The row goes on over the joints of the window, each of which is the only long place here.
#[test]
fn flags_of_the_context_and_of_the_quote_are_one_row() {
    for (last, aoff, att) in [
        ("🇪🇬", 2, [2, 4, 6, 8, 10]),
        ("🇪🇬", 4, [4, 6, 8, 10, 12]),
        // Half a flag after the quote makes nine.
        ("\u{1F1EA}", 2, [2, 4, 6, 8, 10]),
    ] {
        let dir = TempDir::new("request-joints");
        let book = text(&format!("ab{}{last}cd", "🇪🇬".repeat(4)));
        let mut store = store_with(&dir, &book);
        let entry = acquired(&mut store, place(&book, aoff, 8), 1);
        assert_eq!((entry.cl.len(), entry.cr.len()), (0, 0), "{last} {aoff}");
        assert_eq!(entry.att, att);
    }
}

/// docs/specs/evidence-core.md «Пределы записей»: flags are the scalars U+1F1E6 to U+1F1FF.
#[test]
fn nine_flags_in_a_row_are_too_many_and_nine_of_their_neighbours_are_not() {
    let flags = format!("{}\u{1F1E6}", "\u{1F1E6}\u{1F1FF}".repeat(4));
    for (row, fits) in [
        (flags, false),
        ("\u{1F1E5}".repeat(9), true),
        ("\u{1F200}".repeat(9), true),
    ] {
        let dir = TempDir::new("request-nine");
        let book = text(&row);
        let mut store = store_with(&dir, &book);
        let answer = request(&mut store, 100, place(&book, 0, 9), 1).unwrap();
        if fits {
            assert!(matches!(answer, Requested::Stored { .. }), "{row}");
        } else {
            assert_eq!(answer, Requested::BadPlace, "{row}");
        }
    }
}

fn window(e: &Entry) -> (Vec<char>, bool, bool) {
    let win = [&e.cl[..], &e.txt, &e.cr].concat();
    let sot = e.base == e.cl.len() as u64;
    let eot = e.rlen == Some(e.base - e.cl.len() as u64 + win.len() as u64);
    (win, sot, eot)
}

/// Every place of whole graphemes in a text where the windows do not decide everything. The
/// confirmations are those of the definition, and the gate takes all the Entries in one
/// manifest: K4 and K7 hold for each pair, whatever their contexts are.
#[test]
fn entries_of_one_text_agree_and_confirm_what_their_windows_do_not_decide() {
    let dir = TempDir::new("request-agree");
    let marks = "\u{301}".repeat(18);
    let book = text(&format!(
        "a{}क{marks}षb👩\u{200d}👩{marks}\r\nx",
        "🇪🇬".repeat(6)
    ));
    let mut store = store_with(&dir, &book);
    let scalars: Vec<char> = book.text().chars().collect();
    let index = |p: u64| usize::try_from(p).unwrap();
    let whole = |p| Unicode18.boundary(&scalars, true, true, index(p)) == Some(true);
    let mut entries = Vec::new();
    let mut confirmed = 0;
    for aoff in 0..scalars.len() as u64 {
        for len in 1..=scalars.len() as u64 - aoff {
            let here = place(&book, aoff, len);
            let n = u8::try_from(entries.len()).unwrap();
            let answer = request(&mut store, 100, here, n).unwrap();
            let entry = read_entry_of(&store.conn, &here).unwrap();
            if !(whole(aoff) && whole(aoff + len)) {
                assert_eq!((answer, entry), (Requested::BadPlace, None));
                continue;
            }
            let Some(entry) = entry else {
                // More than four flags.
                assert_eq!(answer, Requested::BadPlace);
                assert!(aoff < 13 && len > 8, "{aoff} + {len}");
                continue;
            };
            let (win, sot, eot) = window(&entry);
            let expected: Vec<u64> = (aoff..=aoff + len)
                .filter(|p| {
                    let j = p - aoff + entry.cl.len() as u64;
                    whole(*p) && Unicode18.boundary(&win, sot, eot, index(j)).is_none()
                })
                .collect();
            assert_eq!(entry.att, expected, "{aoff} + {len}");
            confirmed += entry.att.len();
            entries.push(entry);
        }
    }
    assert!(
        entries.len() > 40 && confirmed > 20,
        "{} {confirmed}",
        entries.len()
    );

    let everything = |entries| {
        let m = Manifest {
            schema: idris_codec::SCHEMA,
            entries,
            anchors: vec![],
        };
        let c = RequestContext {
            subj: SubjId(0),
            ter: TerrId(0),
            pur: PurpId(0),
            loc: RUSSIAN,
            sel: None,
        };
        let sk = Skeleton {
            uid: idris_core::UnitId(0),
            items: vec![],
        };
        let pi = policy(100, &book, None);
        gate_a(
            &Unicode18,
            100,
            Digest([0; 32]),
            &m,
            &pi,
            &c,
            Time(100),
            Some(&sk),
        )
    };
    assert!(matches!(
        everything(entries.clone()),
        ReleaseUnit::Released { .. }
    ));
    // The gate does look at them: a boundary where there is none is refused.
    entries[0].att.push(1 << 40);
    assert!(matches!(everything(entries), ReleaseUnit::Withheld(_)));
}

#[test]
fn damaged_entry_is_not_taken_for_the_one_of_its_place() {
    let book = text("one two");
    let here = place(&book, 0, 3);
    for case in 0..5 {
        let dir = TempDir::new("request-damaged");
        let mut store = store_with(&dir, &book);
        let entry = acquired(&mut store, here, 1);
        // A whole Entry, with its own address, but of something else.
        let other = write_entry(&match case {
            0 => Entry { base: 4, ..entry },
            1 => Entry {
                txt: vec!['o'],
                ..entry
            },
            2 => Entry {
                rev: RevId(Digest([7; 32])),
                ..entry
            },
            _ => entry,
        });
        let ev = if case == 3 {
            Digest([7; 32])
        } else {
            other.address
        };
        let body = if case == 4 { &[0][..] } else { &other.bytes };
        damage(
            &store,
            "entry",
            &format!("ev = {}, body = {}", blob(&ev.0), blob(body)),
        );
        let answer = request(&mut store, 100, here, 2);
        assert!(
            matches!(answer, Err(Error::Corrupt("entry"))),
            "{case}: {answer:?}"
        );
        let snapshot = store.snapshot(|| Time(100), rqid(1));
        assert!(
            matches!(snapshot, Err(Error::Corrupt("entry"))),
            "{case}: {snapshot:?}"
        );
    }
}

/// The schema keeps no request without the Entry of its place.
#[test]
fn snapshot_has_neither_a_damaged_anchor_nor_a_request_without_its_entry() {
    let book = text("one two");
    for (table, set, what) in [
        ("anchor", "body = x'00'", "anchor"),
        ("quote_request", "aoff = 1", "request"),
    ] {
        let dir = TempDir::new("request-damaged-snapshot");
        let mut store = store_with(&dir, &book);
        acquired(&mut store, place(&book, 0, 3), 1);
        damage(&store, table, set);
        let snapshot = store.snapshot(|| Time(100), rqid(1));
        assert!(
            matches!(snapshot, Err(Error::Corrupt(w)) if w == what),
            "{table}: {snapshot:?}"
        );
    }
}

#[test]
fn place_of_a_damaged_text_is_an_error_and_not_a_missing_one() {
    let dir = TempDir::new("request-damaged-text");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    damage(&store, "text_revision", "body = x'ff'");
    let answer = request(&mut store, 100, place(&book, 0, 3), 1);
    assert!(
        matches!(answer, Err(Error::Corrupt("text revision"))),
        "{answer:?}"
    );
}

#[test]
fn cleanup_deletes_the_entries_and_requests_of_its_text_only() {
    let dir = TempDir::new("request-cleanup");
    let pair = pair();
    let kept = text("one two");
    let mut store = store_with(&dir, &pair);
    let both = |iss, rvo: &[u64]| {
        let mut both = policy(iss, &pair, Some(Effect::Allow));
        both.rules
            .push(rule(3, Effect::Allow, Op::Storage, kept.rev(), FOREVER));
        both.rules
            .push(rule(4, Effect::Allow, Op::Acquisition, kept.rev(), FOREVER));
        both.rvo = rvo.iter().map(|t| (pair.rev(), Time(*t))).collect();
        both
    };
    publish(&mut store, 101, &both(101, &[200]));
    import(&mut store, 101, &kept).unwrap();
    let gone = place(&pair, 139, 100);
    let scalars: Vec<char> = pair.text().chars().collect();
    let quoted: String = scalars[139..239].iter().collect();
    for (n, here) in [(1, gone), (2, place(&kept, 0, 3))] {
        let answer = request(&mut store, 101, here, n).unwrap();
        assert!(matches!(answer, Requested::Stored { .. }));
    }
    let first = read_entry_of(&store.conn, &gone).unwrap().unwrap();
    store.cleanup(|| Time(101), &CTX).unwrap();
    assert_eq!(
        (count(&store, "entry"), count(&store, "quote_request")),
        (2, 2)
    );

    store.cleanup(|| Time(200), &CTX).unwrap();
    assert_eq!(
        (count(&store, "entry"), count(&store, "quote_request")),
        (1, 1)
    );
    assert!(!leaves_a_trace(&dir.db(), quoted.as_bytes()));
    assert_eq!(
        request(&mut store, 200, gone, 3).unwrap(),
        Requested::Missing
    );
    // Its Provenance stays, and the next acquisition gives another Entry.
    assert_eq!(store.provenance(first.id.0).unwrap().len(), 1);
    publish(&mut store, 200, &both(200, &[]));
    import(&mut store, 200, &pair).unwrap();
    let answer = request(&mut store, 200, gone, 3).unwrap();
    assert!(
        matches!(answer, Requested::Stored { ev, .. } if ev != first.id),
        "{answer:?}"
    );
}

#[test]
fn new_key_deletes_the_requests_and_keeps_the_entries() {
    let dir = TempDir::new("request-key");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    let here = place(&book, 0, 3);
    let entry = acquired(&mut store, here, 1);
    let log = store.audit_records().unwrap();
    add_key(&mut store, 150, [6; 32]);
    assert_eq!(
        (count(&store, "entry"), count(&store, "quote_request")),
        (1, 0)
    );
    let answer = request(&mut store, 150, here, 2).unwrap();
    assert_eq!(answer, stored(2, &entry));
    assert_eq!(store.audit_records().unwrap(), log);
}

/// The columns of a request of the place 0 + 3 of `book`.
fn insert_request(verb: &str, book: &Package, rqid: u8, fb: u8) -> String {
    let (rqid, rev) = (blob(&[rqid; 32]), blob(&book.rev().0.0));
    format!(
        "{verb} INTO quote_request (rqid, rev, aoff, len, fb, loc) \
         VALUES ({rqid}, {rev}, 0, 3, {fb}, zeroblob(8))"
    )
}

/// The columns of an Entry of `book` with an invented address and body.
fn insert_entry(verb: &str, book: &Package, ev: &[u8], aoff: u64, len: u64) -> String {
    let (ev, rev) = (blob(ev), blob(&book.rev().0.0));
    format!(
        "{verb} INTO entry (ev, rev, aoff, len, body) VALUES ({ev}, {rev}, {aoff}, {len}, x'00')"
    )
}

/// A decision about `op` and its execution for the place 4 + 3 of `book`, and no Entry.
fn execute(store: &mut Store, book: &Package, t: u64, op: Op) {
    let mut tr = store.begin(|| Time(t)).unwrap();
    let (decision, d) = tr.decide(op, &CTX, book.rev()).unwrap();
    tr.execute(&Execution {
        decision,
        ctx: d.ctx,
        op: d.op,
        obj: d.obj,
        ppid: d.ppid,
        shown: Shown::Range { off: 4, len: 3 },
    })
    .unwrap();
    tr.commit().unwrap();
}

#[test]
fn schema_does_not_change_or_replace_an_entry_or_a_request() {
    let dir = TempDir::new("request-append-only");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    let EvId(ev) = acquired(&mut store, place(&book, 0, 3), 1).id;
    raw(&store, &insert_request("INSERT", &book, 2, 1)).unwrap();
    execute(&mut store, &book, 100, Op::Acquisition);
    // REPLACE would delete the old row in silence, by either of the two keys.
    let off = store.conn.pragma_update(None, "recursive_triggers", "OFF");
    off.unwrap();
    for sql in [
        "UPDATE entry SET body = x'00'".to_string(),
        "UPDATE quote_request SET fb = 1 - fb".to_string(),
        insert_entry("REPLACE", &book, &ev.0, 4, 3),
        insert_entry("REPLACE", &book, &[7; 32], 0, 3),
        insert_request("REPLACE", &book, 2, 0),
        insert_request("REPLACE", &book, 3, 1),
    ] {
        refused_by(raw(&store, &sql), "idris:append-only");
    }
}

#[test]
fn schema_takes_an_entry_only_with_the_execution_of_its_acquisition() {
    let dir = TempDir::new("request-allowed");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    acquired(&mut store, place(&book, 0, 3), 1);
    let insert =
        |store: &Store, aoff, len| raw(store, &insert_entry("INSERT", &book, &[7; 32], aoff, len));
    execute(&mut store, &book, 100, Op::Storage);
    refused_by(insert(&store, 4, 3), "idris:content");
    execute(&mut store, &book, 100, Op::Acquisition);
    refused_by(insert(&store, 5, 3), "idris:content");
    refused_by(insert(&store, 4, 2), "idris:content");
    at(&mut store, 101);
    refused_by(insert(&store, 4, 3), "idris:content");
    execute(&mut store, &book, 101, Op::Acquisition);
    publish(&mut store, 101, &policy(101, &book, Some(Effect::Allow)));
    refused_by(insert(&store, 4, 3), "idris:content");
    execute(&mut store, &book, 101, Op::Acquisition);
    insert(&store, 4, 3).unwrap();
}

#[test]
fn schema_takes_no_entry_for_the_acquisition_of_another_text() {
    let dir = TempDir::new("request-another-text");
    let [book, other] = ["one two", "six ten"].map(text);
    let mut store = store_with(&dir, &book);
    let mut both = policy(101, &book, Some(Effect::Allow));
    both.rules.push(rule(
        3,
        Effect::Allow,
        Op::Acquisition,
        other.rev(),
        FOREVER,
    ));
    publish(&mut store, 101, &both);
    let insert = insert_entry("INSERT", &book, &[7; 32], 4, 3);
    execute(&mut store, &other, 101, Op::Acquisition);
    refused_by(raw(&store, &insert), "idris:content");
    execute(&mut store, &book, 101, Op::Acquisition);
    assert_eq!(raw(&store, &insert).unwrap(), 1);
}

/// The place of an Entry is that of the execution, which has limits of its own.
#[test]
fn schema_holds_only_whole_values_of_an_entry_and_a_request() {
    let dir = TempDir::new("request-width");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    acquired(&mut store, place(&book, 0, 3), 1);
    execute(&mut store, &book, 100, Op::Acquisition);
    let entry = insert_entry("INSERT", &book, &[7; 32], 4, 3);
    let request = insert_request("INSERT", &book, 2, 1);
    for (whole, n) in [(&entry, 7), (&request, 2)] {
        let [short, address, long] = [31, 32, 33].map(|width| blob(&vec![n; width]));
        refuses_values(&store, whole, &address, &[&short, &long]);
    }
    refuses_values(&store, &request, "3, 1,", &["3, 2,", "3, NULL,"]);
    let widths = ["zeroblob(7)", "zeroblob(9)", "NULL"];
    refuses_values(&store, &request, "zeroblob(8)", &widths);
    for whole in [entry, request] {
        assert_eq!(raw(&store, &whole).unwrap(), 1);
    }
}

#[test]
fn schema_keeps_an_entry_with_its_text() {
    let dir = TempDir::new("request-reference");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    acquired(&mut store, place(&book, 0, 3), 1);
    let cleanup = super::content::insert_cleanup(5, &book.rev().0.0, 1);
    raw(&store, &cleanup).unwrap();
    let delete = "DELETE FROM text_revision";
    let e = raw(&store, delete).unwrap_err().to_string();
    assert!(e.contains("FOREIGN KEY constraint failed"), "{e}");
    for table in ["quote_request", "entry"] {
        assert_eq!(raw(&store, &format!("DELETE FROM {table}")).unwrap(), 1);
    }
    assert_eq!(raw(&store, delete).unwrap(), 1);
}

#[test]
fn schema_deletes_an_entry_or_a_request_only_for_its_reason() {
    let dir = TempDir::new("request-delete");
    let book = text("one two");
    let mut store = store_with(&dir, &book);
    acquired(&mut store, place(&book, 0, 3), 1);
    at(&mut store, 101);
    let delete = |store: &Store, table: &str| raw(store, &format!("DELETE FROM {table}"));
    let cleanup = |store: &Store, rev: &[u8]| {
        raw(store, &super::content::insert_cleanup(5, rev, 1)).unwrap();
    };
    for table in ["quote_request", "entry"] {
        refused_by(delete(&store, table), "idris:content");
        cleanup(&store, &[7; 32]);
        refused_by(delete(&store, table), "idris:content");
    }
    cleanup(&store, &book.rev().0.0);
    at(&mut store, 102);
    for table in ["quote_request", "entry"] {
        refused_by(delete(&store, table), "idris:content");
    }
    cleanup(&store, &book.rev().0.0);
    publish(&mut store, 102, &policy(102, &book, None));
    for table in ["quote_request", "entry"] {
        refused_by(delete(&store, table), "idris:content");
    }
    cleanup(&store, &book.rev().0.0);
    assert_eq!(delete(&store, "quote_request").unwrap(), 1);
    assert_eq!(delete(&store, "entry").unwrap(), 1);

    // With a new key the requests go, but the Entries stay.
    let dir = TempDir::new("request-delete-key");
    let mut store = store_with(&dir, &book);
    acquired(&mut store, place(&book, 0, 3), 1);
    at(&mut store, 101);
    raw(&store, &super::insert_key(1, 101)).unwrap();
    refused_by(delete(&store, "entry"), "idris:content");
    assert_eq!(delete(&store, "quote_request").unwrap(), 1);
}

// SPDX-License-Identifier: MPL-2.0
//! The examples of docs/specs/evidence-core-examples.md. The answers are those
//! of GateA.admitQ of the accepted Rocq model: tests/model/admit_q_examples.txt,
//! computed by generate.sh from admit_q_examples.v. This file repeats the data
//! of that .v; a line of the .txt holds a request and its answer.

use idris_core::*;
use idris_evidence_core::*;

use crate::world::{aid, allow, anchor, deny, digest, ev, fac, rev};

/// `oracle` of the .v: enough for this text and not the rules of UAX #29.
struct Teaching;

impl Graphemes for Teaching {
    fn boundary(&self, win: &[char], sot: bool, eot: bool, j: usize) -> Option<bool> {
        if j == 0 {
            return sot.then_some(true);
        }
        match win.get(j) {
            Some(x) => Some(!('\u{64B}'..='\u{652}').contains(x)),
            None => (j == win.len() && eot).then_some(true),
        }
    }
}

fn entry(id: u64, revision: u64, sides: (&str, &str), txt: &str, att: Vec<u64>) -> Entry {
    Entry {
        id: ev(id),
        rev: rev(revision),
        rlen: None,
        obj: ObjId(digest(revision + 10)),
        base: 100,
        txt: txt.chars().collect(),
        cl: sides.0.chars().collect(),
        cr: sides.1.chars().collect(),
        att,
        orig: OriginId(digest(30)),
    }
}

fn manifest() -> Manifest {
    let pen = "قَلَمٌ";
    let phrase = "قَلَمٌ وَكِتَابٌ";
    let sides = (" ", ".");
    let on = |facsimile, a| Anchor {
        fac: fac(facsimile),
        ..a
    };
    let mut candidate = on(41, anchor(53, 90, 100, 7));
    candidate.st = AnchorStatus::Candidate;
    Manifest {
        schema: 1,
        entries: vec![
            entry(1, 10, sides, phrase, vec![]),
            entry(2, 10, ("", ""), pen, vec![106]),
            entry(3, 10, sides, phrase, vec![]),
            entry(4, 11, sides, phrase, vec![]),
            entry(5, 12, sides, phrase, vec![]),
            entry(6, 13, sides, phrase, vec![]),
        ],
        anchors: vec![
            anchor(51, 90, 17, 7),
            anchor(52, 107, 93, 8),
            candidate,
            on(42, anchor(54, 90, 13, 7)),
            on(43, anchor(55, 90, 20, 1)),
            on(43, anchor(56, 104, 16, 2)),
        ],
    }
}

fn policy() -> Policy {
    let of = |revisions: &[u64], r| Rule {
        obj: Pat::OneOf(revisions.iter().map(|n| rev(*n)).collect()),
        ..r
    };
    Policy {
        pid: PolicyId(digest(1)),
        iss: Time(0),
        delta: 100,
        rules: vec![
            of(&[10, 11, 12], allow(1, 0, 90)),
            of(&[11], deny(2, 0, 90)),
        ],
        rvb: vec![],
        rvo: vec![(rev(12), Time(45))],
        rve: vec![(ev(3), Time(40))],
        rva: vec![(aid(52), Time(70))],
        auth: vec![],
    }
}

fn number(digest: Digest) -> String {
    let (high, low) = digest.0.split_at(24);
    assert_eq!(high, [0; 24]);
    u64::from_be_bytes(low.try_into().expect("8 bytes")).to_string()
}

/// The answer as the .v prints it.
fn printed(answer: Result<QuoteOut, QuoteRefusal>) -> String {
    let q = match answer {
        Ok(q) => q,
        Err(why) => {
            return match why {
                QuoteRefusal::MissingEntry => "missing_entry",
                QuoteRefusal::EvidenceRevoked => "evidence_revoked",
                QuoteRefusal::BadSpan => "bad_span",
                QuoteRefusal::UnverifiedBoundary => "unverified_boundary",
                QuoteRefusal::ContextMismatch => "context_mismatch",
                QuoteRefusal::PermissionDenied => "permission_denied",
                QuoteRefusal::PermissionUnknown => "permission_unknown",
                QuoteRefusal::PermissionRevoked => "permission_revoked",
                QuoteRefusal::UnverifiedPage => "unverified_page",
            }
            .to_string();
        }
    };
    let page = match q.page {
        PageState::NoClaim => "no_claim".to_string(),
        PageState::TextOnly { fac } => format!("text_only fac={}", number(fac.0)),
        PageState::Verified {
            fac,
            pages,
            anchors,
        } => {
            let pages: Vec<String> = pages.iter().map(|p| p.0.to_string()).collect();
            let anchors: Vec<String> = anchors.iter().map(|a| number(a.0)).collect();
            let (pages, anchors) = (pages.join(","), anchors.join(","));
            format!(
                "verified fac={} pages={pages} anchors={anchors}",
                number(fac.0)
            )
        }
    };
    let txt: Vec<String> = q.txt.iter().map(|x| u32::from(*x).to_string()).collect();
    format!(
        "quote aoff={} vu={} {page} txt={}",
        q.aoff,
        q.vu.0,
        txt.join(",")
    )
}

#[test]
fn answers_agree_with_the_model() {
    let (m, pi) = (manifest(), policy());
    let mut lines = include_str!("../model/admit_q_examples.txt").lines();
    assert_eq!(lines.next(), Some("G2-G5 accept"));
    let mut cases = 0;
    for line in lines {
        let (request, expected) = line.split_once(" : ").expect("a request and its answer");
        let mut fields = request.split(' ');
        let mut field = |name: &str| {
            let (key, value) = fields.next()?.split_once('=')?;
            assert_eq!(key, name, "{line}");
            (value != "-").then_some(value)
        };
        let number = |x: &str| x.parse::<u64>().expect("a number");
        let t = Time(field("t").map(number).expect("a moment"));
        let sel = field("sel").map(|x| rev(number(x)));
        let s = QuoteItem {
            pid: PropId(1),
            ev: ev(field("ev").map(number).expect("an address")),
            off: field("off").map(number).expect("an offset"),
            len: field("len").map(number).expect("a length"),
            preq: field("fac")
                .map(|x| fac(number(x)))
                .zip(field("fb"))
                .map(|(fac, fb)| PageRequest {
                    fac,
                    fallback: fb == "yes",
                }),
        };
        let c = RequestContext {
            subj: SubjId(1),
            ter: TerrId(1),
            pur: PurpId(1),
            loc: Lang(1),
            sel,
        };
        let answer = admit_q(&Teaching, digest(1), &m, &pi, &c, t, &s);
        assert_eq!(printed(answer), expected, "{request}");
        cases += 1;
    }
    assert_eq!(cases, 25);
}

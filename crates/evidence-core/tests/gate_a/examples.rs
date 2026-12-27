// SPDX-License-Identifier: MPL-2.0
//! The examples of docs/specs/evidence-core-examples.md for the whole unit. The
//! answers are those of GateA.gate_a of the accepted Rocq model:
//! tests/model/gate_a_examples.txt, computed by generate.sh from
//! gate_a_examples.v. `input` repeats the data of that .v by the name of the
//! example; a line of the .txt holds a name and its answer.

use idris_core::*;
use idris_evidence_core::*;

use crate::phrase::{Teaching, entry, manifest, number, policy, printed};
use crate::world::{allow, anchor, digest, ev, fac, rev};

const PEN: &str = "قَلَمٌ";
const PHRASE: &str = "قَلَمٌ وَكِتَابٌ";

/// `torn` of the .v: an implementation of the boundaries that contradicts
/// itself.
struct Torn;

impl Graphemes for Torn {
    fn boundary(&self, win: &[char], _: bool, _: bool, _: usize) -> Option<bool> {
        Some(win.len() == 18)
    }
}

struct Input {
    torn: bool,
    m: Manifest,
    pi: Policy,
    t: u64,
    sk: Option<Skeleton>,
}

fn quote(pid: u64, entry: u64, len: u64, facsimile: Option<u64>) -> SkeletonItem {
    SkeletonItem::Quote(QuoteItem {
        pid: PropId(pid),
        ev: ev(entry),
        off: 0,
        len,
        preq: facsimile.map(|n| PageRequest {
            fac: fac(n),
            fallback: false,
        }),
    })
}

fn unknown(pid: u64, tag: u64) -> SkeletonItem {
    SkeletonItem::Unknown {
        pid: PropId(pid),
        tag,
        body: vec![],
    }
}

fn skeleton(items: Vec<SkeletonItem>) -> Option<Skeleton> {
    let uid = UnitId(500);
    Some(Skeleton { uid, items })
}

/// One more entry with the text `txt`, of revision 20 unless said otherwise.
fn more(txt: &str) -> Entry {
    Entry {
        obj: ObjId(digest(30)),
        ..entry(7, 20, ("", ""), txt, vec![])
    }
}

/// The same of revision 10, whose object is 20.
fn sibling(txt: &str) -> Entry {
    entry(7, 10, ("", ""), txt, vec![])
}

fn rules(iss: u64, delta: u64, rules: Vec<Rule>) -> Policy {
    Policy {
        iss: Time(iss),
        delta,
        rules,
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        ..policy()
    }
}

fn input(name: &str) -> Input {
    let mut x = Input {
        torn: false,
        m: manifest(),
        pi: policy(),
        t: 50,
        sk: skeleton(vec![quote(1, 1, 6, None)]),
    };
    let twice = || skeleton(vec![quote(1, 1, 6, None), quote(1, 1, 16, None)]);
    let four = || {
        vec![
            quote(1, 1, 6, None),
            quote(2, 9, 6, None),
            unknown(3, 9),
            quote(4, 1, 16, Some(40)),
        ]
    };
    let repeated = x.m.entries[5].clone();
    let rlen = |n, e| Entry { rlen: Some(n), ..e };
    let entries = &mut x.m.entries;
    match name {
        "one quote" => {}
        "four items" => x.sk = skeleton(four()),
        "same items, other order" => x.sk = skeleton(four().into_iter().rev().collect()),
        "same quote, two pids" => {
            x.sk = skeleton(vec![quote(1, 1, 6, None), quote(2, 1, 6, None)]);
        }
        "page disputed" => {
            x.sk = skeleton(vec![quote(1, 1, 6, Some(43)), quote(2, 1, 6, None)]);
        }
        "only a refusal" => x.sk = skeleton(vec![quote(1, 9, 6, None)]),
        "no items" => x.sk = skeleton(vec![]),
        "last moment" => x.t = 99,
        "not decoded" => x.sk = None,
        "K1 entry twice" => entries.push(repeated),
        "K1 anchor twice" => x.m.anchors.push(anchor(51, 90, 17, 7)),
        "K3 left context before the start" => entries.push(Entry {
            base: 0,
            cl: vec![' '],
            ..more(PEN)
        }),
        "K3 beyond the revision" => entries.push(rlen(105, more(PEN))),
        "K3 up to the end of the revision" => entries.push(rlen(106, more(PEN))),
        "K4 other scalar" => entries.push(sibling("ك")),
        "K4 other object" => entries.push(Entry {
            obj: ObjId(digest(21)),
            ..sibling(PEN)
        }),
        "K4 other length" => entries.extend([
            rlen(200, sibling(PEN)),
            Entry {
                id: ev(8),
                ..rlen(201, sibling(PEN))
            },
        ]),
        "K4 window beyond a known length" => {
            entries.push(rlen(110, sibling(PEN)));
            x.m.anchors.clear();
        }
        "K4 the same, known length first" => {
            entries.insert(0, rlen(110, sibling(PEN)));
            x.m.anchors.clear();
        }
        "K5 empty anchor" => x.m.anchors.push(anchor(57, 100, 0, 7)),
        "K5 no entry of the revision" => x.m.anchors.push(Anchor {
            rev: rev(21),
            ..anchor(57, 100, 6, 7)
        }),
        "K5 beyond the revision" => {
            entries.push(rlen(106, more(PEN)));
            x.m.anchors.push(Anchor {
                rev: rev(20),
                ..anchor(57, 100, 7, 7)
            });
        }
        "K7 confirmed outside the text" => entries.push(Entry {
            att: vec![107],
            ..more(PEN)
        }),
        "K7 confirmed inside a cluster" => entries.push(Entry {
            att: vec![101],
            ..more(PEN)
        }),
        "K7 confirmed against another window" => entries.push(Entry {
            base: 101,
            att: vec![101],
            ..sibling("\u{64E}")
        }),
        "K7 windows disagree" => {
            x.torn = true;
            entries.truncate(1);
            entries.push(sibling(PHRASE));
            x.m.anchors.clear();
        }
        "rule number twice" => x.pi = rules(0, 100, vec![allow(1, 0, 90), allow(1, 0, 80)]),
        "rule never in force" => x.pi = rules(0, 100, vec![allow(1, 0, 90), allow(2, 60, 60)]),
        "policy of no duration" => x.pi = rules(50, 0, vec![allow(1, 0, 90)]),
        "policy ended" => x.t = 100,
        "policy not begun" => x.pi = rules(51, 100, vec![allow(1, 0, 90)]),
        "policy just begun" => x.pi = rules(50, 100, vec![allow(1, 0, 90)]),
        "pid twice" => x.sk = twice(),
        "five items" => x.sk = skeleton((1..=5).map(|pid| unknown(pid, 9)).collect()),
        "G1 before G2" => {
            entries.push(repeated);
            x.sk = None;
        }
        "G2 before G3" => {
            entries.push(repeated);
            x.pi = rules(0, 0, vec![]);
        }
        "G3 before G4" => (x.pi, x.t) = (rules(0, 100, vec![allow(1, 60, 60)]), 100),
        "G4 before G6" => (x.t, x.sk) = (100, twice()),
        _ => panic!("no data for the example {name:?}"),
    }
    x
}

/// The answer as the .v prints it.
fn unit(answer: ReleaseUnit) -> String {
    let (h, items) = match answer {
        ReleaseUnit::Released { header, items } => (header, items),
        ReleaseUnit::Withheld(why) => {
            let why = match why {
                UnitRefusal::MalformedUnit => "malformed_unit",
                UnitRefusal::InvalidSnapshot => "invalid_snapshot",
                UnitRefusal::InvalidPolicy => "invalid_policy",
                UnitRefusal::StalePolicy => "stale_policy",
                UnitRefusal::InvalidUnit => "invalid_unit",
            };
            return format!("withheld {why}");
        }
    };
    let mut out = format!(
        "unit uid={} kid={} ppid={} t={} sel={}",
        h.uid.0,
        number(h.kid),
        number(h.ppid.0),
        h.at.0,
        h.c.sel.map_or("-".to_string(), |rev| number(rev.0))
    );
    for item in items {
        out += &match item {
            ReleaseItem::Quote { pid, decision } => {
                format!(" | pid={} {}", pid.0, printed(decision))
            }
            ReleaseItem::Unknown { pid, tag } => {
                format!(" | pid={} tag={tag} unsupported_type", pid.0)
            }
        };
    }
    out
}

#[test]
fn answers_agree_with_the_model() {
    let c = RequestContext {
        subj: SubjId(1),
        ter: TerrId(1),
        pur: PurpId(1),
        loc: Lang(1),
        sel: None,
    };
    let kid = digest(77);
    let mut cases = 0;
    for line in include_str!("../model/gate_a_examples.txt").lines() {
        let (name, expected) = line.split_once(" : ").expect("a name and an answer");
        let x = input(name);
        let (t, sk) = (Time(x.t), x.sk.as_ref());
        let answer = if x.torn {
            gate_a(&Torn, 4, kid, &x.m, &x.pi, &c, t, sk)
        } else {
            gate_a(&Teaching, 4, kid, &x.m, &x.pi, &c, t, sk)
        };
        assert_eq!(unit(answer), expected, "{name}");
        cases += 1;
    }
    assert_eq!(cases, 38);
}

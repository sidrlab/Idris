// SPDX-License-Identifier: MPL-2.0
//! The quote of "ABCD" from Entry 1 at the moment 50, and what a test can
//! change in it.

use std::cell::RefCell;

use idris_core::*;
use idris_evidence_core::gate_parts::admit_q;
use idris_evidence_core::*;

/// One question to the parameter gbw: window, sot, eot, position.
pub type Question = (Vec<char>, bool, bool, usize);

/// A named change of the world, and one that takes a moment.
pub type Change = (&'static str, fn(&mut World));
pub type ChangeAt = (&'static str, fn(&mut World, Time));

pub struct World {
    /// Window positions where gbw answers "no boundary" and where it cannot
    /// tell; it answers "boundary" at all others.
    pub no: Vec<usize>,
    pub unknown: Vec<usize>,
    asked: RefCell<Vec<Question>>,
    pub m: Manifest,
    pub pi: Policy,
    pub c: RequestContext,
    pub t: Time,
    pub s: QuoteItem,
}

impl Graphemes for World {
    fn boundary(&self, win: &[char], sot: bool, eot: bool, j: usize) -> Option<bool> {
        self.asked.borrow_mut().push((win.to_vec(), sot, eot, j));
        if self.unknown.contains(&j) {
            return None;
        }
        Some(!self.no.contains(&j))
    }
}

impl World {
    pub fn admit(&self) -> Result<QuoteOut, QuoteRefusal> {
        self.asked.borrow_mut().clear();
        let kid = digest(2);
        admit_q(self, kid, &self.m, &self.pi, &self.c, self.t, &self.s)
    }

    /// What the last `admit` asked gbw, by position.
    pub fn asked(&self) -> Vec<Question> {
        let mut asked = self.asked.borrow().clone();
        asked.sort_by_key(|q| q.3);
        asked
    }

    /// The deadline of a quote.
    #[track_caller]
    pub fn vu(&self) -> u64 {
        self.admit().expect("a quote").vu.0
    }

    /// The pages and the Anchors of a quote with a verified page.
    #[track_caller]
    pub fn verified(&self) -> (Vec<u64>, Vec<AnchorId>) {
        match self.admit().expect("a quote").page {
            PageState::Verified { pages, anchors, .. } => {
                (pages.iter().map(|p| p.0).collect(), anchors)
            }
            other => panic!("expected verified pages, got {other:?}"),
        }
    }

    pub fn entry(&mut self) -> &mut Entry {
        &mut self.m.entries[0]
    }

    pub fn rule(&mut self) -> &mut Rule {
        &mut self.pi.rules[0]
    }

    /// Ask for the pages of facsimile 40.
    pub fn ask_page(&mut self, fallback: bool) {
        let fac = fac(40);
        self.s.preq = Some(PageRequest { fac, fallback });
    }
}

/// The digest with this number, big-endian.
pub fn digest(n: u64) -> Digest {
    let mut bytes = [0; 32];
    bytes[24..].copy_from_slice(&n.to_be_bytes());
    Digest(bytes)
}

pub fn ev(n: u64) -> EvId {
    EvId(digest(n))
}

pub fn rev(n: u64) -> RevId {
    RevId(digest(n))
}

pub fn fac(n: u64) -> FacId {
    FacId(digest(n))
}

pub fn aid(n: u64) -> AnchorId {
    AnchorId(digest(n))
}

/// Entry 1 of revision 10 lies at 100..104 with a scalar of context on each
/// side. Its text is quoted whole, no page is asked. Rule 1 allows it in
/// [0, 900), the policy is fresh until 1000.
pub fn world() -> World {
    let entry = Entry {
        id: ev(1),
        rev: rev(10),
        rlen: None,
        obj: ObjId(digest(20)),
        base: 100,
        txt: vec!['A', 'B', 'C', 'D'],
        cl: vec!['<'],
        cr: vec!['>'],
        att: vec![],
        orig: OriginId(digest(30)),
    };
    World {
        no: vec![],
        unknown: vec![],
        asked: RefCell::new(vec![]),
        m: Manifest {
            schema: 1,
            entries: vec![entry],
            anchors: vec![],
        },
        pi: Policy {
            pid: PolicyId(digest(3)),
            iss: Time(0),
            delta: 1000,
            rules: vec![allow(1, 0, 900)],
            rvb: vec![],
            rvo: vec![],
            rve: vec![],
            rva: vec![],
            auth: vec![],
        },
        c: RequestContext {
            subj: SubjId(4),
            ter: TerrId(5),
            pur: PurpId(6),
            loc: Lang(7),
            sel: None,
        },
        t: Time(50),
        s: QuoteItem {
            pid: PropId(8),
            ev: ev(1),
            off: 0,
            len: 4,
            preq: None,
        },
    }
}

/// A rule for every citation in [from, until); its basis has the same number.
pub fn allow(n: u64, from: u64, until: u64) -> Rule {
    Rule {
        rid: RuleId(n),
        eff: Effect::Allow,
        subj: Pat::Any,
        obj: Pat::Any,
        ter: Pat::Any,
        pur: Pat::Any,
        op: Op::Citation,
        prv: Pat::Any,
        basis: BasisId(n),
        from: Time(from),
        until: Time(until),
    }
}

pub fn deny(n: u64, from: u64, until: u64) -> Rule {
    Rule {
        eff: Effect::Deny,
        ..allow(n, from, until)
    }
}

/// A verified Anchor of revision 10 and facsimile 40 at off..off + len.
pub fn anchor(n: u64, off: u64, len: u64, page: u64) -> Anchor {
    Anchor {
        aid: aid(n),
        rev: rev(10),
        off,
        len,
        fac: fac(40),
        page: PageIdx(page),
        label: vec![],
        st: AnchorStatus::Verified,
        basis: AnchorBasis {
            method: 1,
            reviewer: None,
            prov: OriginId(digest(30)),
        },
    }
}

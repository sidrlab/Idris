// SPDX-License-Identifier: MPL-2.0
//! The admission of one quote: admitQ of A1-r5 Def. 10.2, `GateA.admitQ` of
//! the model.

use idris_core::{
    AnchorId, Digest, EvId, FacId, Lang, ObjId, Op, OriginId, PageIdx, PolicyId, PropId, PurpId,
    RevId, SubjId, TerrId, Time,
};

use crate::boundary::{Boundary, Graphemes, bstat, window};
use crate::page::cover;
use crate::policy::{PolicyDecision, Req, eval, lease_q, revoked};
use crate::span::append;
use crate::{Manifest, Policy, lookup, quote_end, slice};

/// The context c of the gate (Def. 6.1). `idris_core::Context` is only the
/// triple (subj, ter, pur) of the PEP.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RequestContext {
    pub subj: SubjId,
    pub ter: TerrId,
    pub pur: PurpId,
    /// The language of interface labels; no decision depends on it.
    pub loc: Lang,
    /// The revision the user selected: a quote from another one is refused.
    pub sel: Option<RevId>,
}

/// A request for the pages of the quote in a facsimile. With `fallback` a
/// quote without them is accepted and marked [`PageState::TextOnly`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PageRequest {
    pub fac: FacId,
    pub fallback: bool,
}

/// The requested quote, SQ of Def. 7.1: `len` scalars of the text of the entry
/// `ev` from `off`, counted from the start of that text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct QuoteItem {
    pub pid: PropId,
    pub ev: EvId,
    pub off: u64,
    pub len: u64,
    pub preq: Option<PageRequest>,
}

/// PageSt of Def. 9.1.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PageState {
    /// No page was requested.
    NoClaim,
    Verified {
        fac: FacId,
        /// In the order of the text, neighbouring equal ones merged.
        pages: Vec<PageIdx>,
        /// The Anchors the claim rests on, strictly ascending.
        anchors: Vec<AnchorId>,
    },
    /// The pages were requested and could not be verified.
    TextOnly { fac: FacId },
}

/// The admitted quote, QuoteOut of Def. 9.1.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct QuoteOut {
    pub pid: PropId,
    pub txt: Vec<char>,
    pub ev: EvId,
    pub off: u64,
    pub len: u64,
    pub rev: RevId,
    pub obj: ObjId,
    pub orig: OriginId,
    /// Offset of `txt` in the revision.
    pub aoff: u64,
    pub kid: Digest,
    pub ppid: PolicyId,
    pub page: PageState,
    /// The first moment at which the answer can change.
    pub vu: Time,
}

/// The reasons of Def. 9.2 that admitQ can give, DW of the model.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuoteRefusal {
    MissingEntry,
    EvidenceRevoked,
    BadSpan,
    UnverifiedBoundary,
    ContextMismatch,
    PermissionDenied,
    PermissionUnknown,
    PermissionRevoked,
    UnverifiedPage,
}

/// QS4: `rev` is the revision selected, or none is.
fn selected(sel: Option<RevId>, rev: RevId) -> bool {
    match sel {
        None => true,
        Some(sel) => sel == rev,
    }
}

/// The page state of the span [start, stop) of the revision `rq.obj` and the
/// deadline of the quote; `None` when the pages requested are not verified and
/// the request has no fallback.
///
/// The deadline depends on the Anchors even when they do not suffice for a
/// page, so it is taken here, before they move into the answer.
fn page_claim(
    m: &Manifest,
    pi: &Policy,
    rq: &Req,
    ev: EvId,
    preq: Option<PageRequest>,
    start: u64,
    stop: u64,
) -> Option<(PageState, Time)> {
    let Some(p) = preq else {
        return Some((PageState::NoClaim, lease_q(pi, rq, ev, &[])));
    };
    let found = cover(m, pi, rq.at, rq.obj, p.fac, start, stop);
    let vu = lease_q(pi, rq, ev, &found.used);
    match found.pages {
        Some(pages) => {
            let page = PageState::Verified {
                fac: p.fac,
                pages,
                anchors: found.used,
            };
            Some((page, vu))
        }
        None if p.fallback => Some((PageState::TextOnly { fac: p.fac }, vu)),
        None => None,
    }
}

/// admitQ(M, Π, c, t, s) of Def. 10.2: the quote, or the reason of the first of
/// the steps QS1-QS7 that fails. `kid` is the digest of `m`, `g` the parameter
/// gbw.
///
/// The answer is that of the model, with one exception: when
/// base + off + len ≥ 2⁶⁴, QS6 refuses with `BadSpan`, whatever the page
/// request. G2 (K3) excludes such an entry before the gate gets here. The
/// checks G1-G6 are the caller's: neither the uniqueness of the address nor the
/// freshness of `pi` is checked.
pub fn admit_q<G: Graphemes>(
    g: &G,
    kid: Digest,
    m: &Manifest,
    pi: &Policy,
    c: &RequestContext,
    t: Time,
    s: &QuoteItem,
) -> Result<QuoteOut, QuoteRefusal> {
    // QS1
    let Some(e) = lookup(s.ev, m) else {
        return Err(QuoteRefusal::MissingEntry);
    };
    if revoked(&pi.rve, &e.id, t) {
        return Err(QuoteRefusal::EvidenceRevoked);
    }

    // QS2. After quote_end the slice always exists; its None would mean the
    // same: the span leaves the text.
    let Some(end) = quote_end(s.off, s.len, e.txt.len()) else {
        return Err(QuoteRefusal::BadSpan);
    };
    let Some(txt) = slice(&e.txt, s.off, s.len) else {
        return Err(QuoteRefusal::BadSpan);
    };

    // QS3: a cut cluster at either end is named before an undecided one.
    let w = window(e);
    match (bstat(g, e, &w, s.off), bstat(g, e, &w, end)) {
        (Boundary::No, _) | (_, Boundary::No) => return Err(QuoteRefusal::BadSpan),
        (Boundary::Unknown, _) | (_, Boundary::Unknown) => {
            return Err(QuoteRefusal::UnverifiedBoundary);
        }
        (Boundary::Yes, Boundary::Yes) => {}
    }

    // QS4
    if !selected(c.sel, e.rev) {
        return Err(QuoteRefusal::ContextMismatch);
    }

    // QS5
    let rq = Req {
        subj: c.subj,
        obj: e.rev,
        op: Op::Citation,
        ter: c.ter,
        pur: c.pur,
        prv: None,
        at: t,
    };
    match eval(pi, &rq) {
        PolicyDecision::Allow => {}
        PolicyDecision::DenyRevoked => return Err(QuoteRefusal::PermissionRevoked),
        PolicyDecision::DenyRule => return Err(QuoteRefusal::PermissionDenied),
        PolicyDecision::Unknown => return Err(QuoteRefusal::PermissionUnknown),
    }

    // QS6. Beyond this refusal every position of the span fits into u64.
    let (Some(start), Some(stop)) = (e.base.checked_add(s.off), e.base.checked_add(end)) else {
        return Err(QuoteRefusal::BadSpan);
    };
    let Some((page, vu)) = page_claim(m, pi, &rq, e.id, s.preq, start, stop) else {
        return Err(QuoteRefusal::UnverifiedPage);
    };

    // QS7
    let mut text = Vec::new();
    append(&mut text, txt);
    Ok(QuoteOut {
        pid: s.pid,
        txt: text,
        ev: s.ev,
        off: s.off,
        len: s.len,
        rev: e.rev,
        obj: e.obj,
        orig: e.orig,
        aoff: start,
        kid,
        ppid: pi.pid,
        page,
        vu,
    })
}

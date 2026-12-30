// SPDX-License-Identifier: MPL-2.0
//! The values of `../reference/values.v` and `values.py`, under the same names.

use idris_codec::{Inputs, Meta, Origin, OriginKind, OriginMethod, QuoteRequest, SignedUnit};
use idris_core::*;
use idris_evidence_core::*;

use crate::{digest, text};

// ---------- Entries, Anchors, the manifest ----------

pub fn entry() -> Entry {
    Entry {
        id: EvId(digest(1)),
        rev: RevId(digest(2)),
        rlen: Some(3),
        obj: ObjId(digest(4)),
        base: 5,
        txt: text("A\u{628}\u{915}\u{1F600}"),
        cl: text("B\u{629}"),
        cr: text("\u{FEFF}C"),
        att: vec![12, 13, 12],
        orig: OriginId(digest(14)),
    }
}

pub fn entry_empty() -> Entry {
    Entry {
        id: EvId(digest(256)),
        rlen: None,
        base: 0,
        txt: vec![],
        cl: vec![],
        cr: vec![],
        att: vec![],
        ..entry()
    }
}

/// The address of `entry` with another content.
pub fn entry_again() -> Entry {
    Entry {
        id: EvId(digest(1)),
        rev: RevId(digest(3)),
        base: 5,
        txt: text("A"),
        ..entry_empty()
    }
}

pub fn anchor() -> Anchor {
    Anchor {
        aid: AnchorId(digest(1)),
        rev: RevId(digest(2)),
        off: 3,
        len: 4,
        fac: FacId(digest(5)),
        page: PageIdx(6),
        label: text("\u{661}\u{7}"),
        st: AnchorStatus::Candidate,
        basis: AnchorBasis {
            method: 8,
            reviewer: Some(ReviewerId(9)),
            prov: OriginId(digest(10)),
        },
    }
}

pub fn anchor_verified() -> Anchor {
    Anchor {
        aid: AnchorId(digest(2)),
        label: text("1"),
        st: AnchorStatus::Verified,
        basis: AnchorBasis {
            method: 8,
            reviewer: None,
            prov: OriginId(digest(10)),
        },
        ..anchor()
    }
}

pub fn anchor_unavailable() -> Anchor {
    Anchor {
        aid: AnchorId(digest(256)),
        label: vec![],
        st: AnchorStatus::Unavailable,
        ..anchor()
    }
}

pub fn manifest() -> Manifest {
    Manifest {
        schema: 1,
        entries: vec![entry(), entry_again(), entry_empty()],
        anchors: vec![anchor(), anchor_verified(), anchor_unavailable()],
    }
}

pub fn manifest_empty() -> Manifest {
    Manifest {
        schema: 1,
        entries: vec![],
        anchors: vec![],
    }
}

// ---------- The policy ----------

fn one_of<T>(l: impl IntoIterator<Item = T>) -> Pat<T> {
    Pat::OneOf(l.into_iter().collect())
}

pub fn policy_empty() -> Policy {
    Policy {
        pid: PolicyId(digest(1)),
        iss: Time(2),
        delta: 3,
        rules: vec![],
        rvb: vec![],
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        auth: vec![],
    }
}

pub fn policy() -> Policy {
    let deny = Rule {
        rid: RuleId(1),
        eff: Effect::Deny,
        subj: one_of([SubjId(2)]),
        obj: one_of([4, 3].map(|n| RevId(digest(n)))),
        ter: Pat::Any,
        pur: one_of([]),
        op: Op::ExternalModel,
        prv: one_of([ProvId(6)]),
        basis: BasisId(7),
        from: Time(8),
        until: Time(9),
    };
    let allow = Rule {
        rid: RuleId(10),
        eff: Effect::Allow,
        subj: Pat::Any,
        obj: Pat::Any,
        ter: one_of([TerrId(11)]),
        pur: one_of([PurpId(12), PurpId(13)]),
        op: Op::Citation,
        prv: Pat::Any,
        basis: BasisId(14),
        from: Time(15),
        until: Time(16),
    };
    let revoked = AuthEntry {
        reviewer: ReviewerId(14),
        key: KeyId(digest(15)),
        proto: ProtoId(digest(16)),
        tl: one_of([Lang(17), Lang(18)]),
        from: Time(19),
        until: Time(20),
        revoked: Some(Time(21)),
    };
    let standing = AuthEntry {
        reviewer: ReviewerId(22),
        key: KeyId(digest(23)),
        proto: ProtoId(digest(24)),
        tl: Pat::Any,
        from: Time(25),
        until: Time(26),
        revoked: None,
    };
    Policy {
        rules: vec![deny, allow],
        rvb: vec![(BasisId(4), Time(5))],
        rvo: vec![(RevId(digest(6)), Time(7))],
        rve: vec![(EvId(digest(8)), Time(9)), (EvId(digest(10)), Time(11))],
        rva: vec![(AnchorId(digest(12)), Time(13))],
        auth: vec![revoked, standing],
        ..policy_empty()
    }
}

/// The rule number i has the operation number i.
pub fn policy_operations() -> Policy {
    let operations = [
        Op::Citation,
        Op::Translation,
        Op::DerivedDisplay,
        Op::ExternalModel,
        Op::Ocr,
        Op::Acquisition,
        Op::Storage,
        Op::Index,
        Op::Discovery,
        Op::RemoteView,
        Op::Export,
        Op::Log,
        Op::Debug,
        Op::Cache,
        Op::Offline,
        Op::Redistribution,
    ];
    let rule = |(i, op)| Rule {
        rid: RuleId(i),
        eff: Effect::Allow,
        subj: Pat::Any,
        obj: Pat::Any,
        ter: Pat::Any,
        pur: Pat::Any,
        op,
        prv: Pat::Any,
        basis: BasisId(20),
        from: Time(21),
        until: Time(22),
    };
    Policy {
        rules: (0..).zip(operations).map(rule).collect(),
        ..policy_empty()
    }
}

// ---------- The skeleton ----------

pub fn quote_item(
    pid: u64,
    ev: u64,
    off: u64,
    len: u64,
    preq: Option<(u64, bool)>,
) -> SkeletonItem {
    SkeletonItem::Quote(QuoteItem {
        pid: PropId(pid),
        ev: EvId(digest(ev)),
        off,
        len,
        preq: preq.map(|(fac, fallback)| PageRequest {
            fac: FacId(digest(fac)),
            fallback,
        }),
    })
}

pub fn unknown_item(pid: u64, tag: u64, body: &[u8]) -> SkeletonItem {
    SkeletonItem::Unknown {
        pid: PropId(pid),
        tag,
        body: body.to_vec(),
    }
}

pub fn skeleton() -> Skeleton {
    Skeleton {
        uid: UnitId(1),
        items: vec![
            quote_item(2, 3, 4, 5, Some((6, true))),
            quote_item(7, 8, 9, 10, Some((11, false))),
            quote_item(12, 13, 14, 15, None),
            unknown_item(16, 99, &[1, 2, 203]),
            unknown_item(17, 2, &[]),
        ],
    }
}

pub fn skeleton_empty() -> Skeleton {
    Skeleton {
        uid: UnitId(1),
        items: vec![],
    }
}

// ---------- The unit ----------

fn quote(page: PageState) -> QuoteOut {
    QuoteOut {
        pid: PropId(31),
        txt: text("A\u{628}"),
        ev: EvId(digest(32)),
        off: 33,
        len: 34,
        rev: RevId(digest(35)),
        obj: ObjId(digest(36)),
        orig: OriginId(digest(37)),
        aoff: 38,
        kid: digest(39),
        ppid: PolicyId(digest(40)),
        page,
        vu: Time(41),
    }
}

fn header(sel: Option<RevId>) -> UnitHeader {
    UnitHeader {
        uid: UnitId(1),
        kid: digest(2),
        ppid: PolicyId(digest(3)),
        c: RequestContext {
            subj: SubjId(4),
            ter: TerrId(5),
            pur: PurpId(6),
            loc: Lang(7),
            sel,
        },
        at: Time(9),
    }
}

/// A verified page with these Anchors.
pub fn verified(anchors: &[u64]) -> PageState {
    PageState::Verified {
        fac: FacId(digest(42)),
        pages: [44, 43, 44].map(PageIdx).to_vec(),
        anchors: anchors.iter().map(|n| AnchorId(digest(*n))).collect(),
    }
}

/// A unit of admitted quotes with these page states.
pub fn unit_of(pages: Vec<PageState>) -> ReleaseUnit {
    let quotes = (11..).zip(pages).map(|(pid, page)| ReleaseItem::Quote {
        pid: PropId(pid),
        decision: Ok(quote(page)),
    });
    ReleaseUnit::Released {
        header: header(Some(RevId(digest(8)))),
        items: quotes.collect(),
    }
}

pub fn unit() -> ReleaseUnit {
    let pages = vec![
        verified(&[45, 46, 256]),
        PageState::NoClaim,
        PageState::TextOnly {
            fac: FacId(digest(42)),
        },
    ];
    let refusals = [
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
    let mut unit = unit_of(pages);
    if let ReleaseUnit::Released { items, .. } = &mut unit {
        items.extend((14..).zip(refusals).map(|(pid, w)| ReleaseItem::Quote {
            pid: PropId(pid),
            decision: Err(w),
        }));
        items.extend((23..).zip([99, 0]).map(|(pid, tag)| ReleaseItem::Unknown {
            pid: PropId(pid),
            tag,
        }));
    }
    unit
}

pub fn unit_empty() -> ReleaseUnit {
    ReleaseUnit::Released {
        header: header(None),
        items: vec![],
    }
}

// ---------- The origin ----------

pub fn origin(kind: OriginKind, method: OriginMethod) -> Origin {
    Origin {
        kind,
        method,
        source: digest(2),
    }
}

pub fn acquisition(run: u64) -> OriginMethod {
    OriginMethod::Acquisition {
        run,
        core: text("0.0.1"),
        t: Time(3),
    }
}

// ---------- What is signed ----------

/// The numbers from `first` in the first four fields.
fn context(first: u64, sel: Option<RevId>) -> RequestContext {
    RequestContext {
        subj: SubjId(first),
        ter: TerrId(first + 1),
        pur: PurpId(first + 2),
        loc: Lang(first + 3),
        sel,
    }
}

pub fn request() -> QuoteRequest {
    QuoteRequest {
        rqid: digest(51),
        c: context(52, Some(RevId(digest(56)))),
        rev: RevId(digest(57)),
        aoff: 58,
        len: 59,
        preq: Some(PageRequest {
            fac: FacId(digest(60)),
            fallback: true,
        }),
    }
}

pub fn request_no_page() -> QuoteRequest {
    QuoteRequest {
        c: context(52, None),
        preq: None,
        ..request()
    }
}

/// `signed` of values.v.
pub fn signed(unit: ReleaseUnit, sel: Option<RevId>) -> SignedUnit {
    SignedUnit {
        meta: Meta {
            rqid: digest(61),
            c: context(62, sel),
            t_s: Time(67),
            ppid: PolicyId(digest(68)),
            kid: digest(69),
        },
        unit,
        dsk: digest(70),
        dreq: digest(72),
        inputs: Inputs {
            dpay: digest(71),
            d_o: digest(73),
            d_h: digest(74),
            d_rv: digest(75),
            d_x: digest(76),
        },
        key_id: digest(77),
    }
}

pub fn signed_unit() -> SignedUnit {
    signed(unit(), Some(RevId(digest(66))))
}

pub fn signed_unit_withheld() -> SignedUnit {
    signed(ReleaseUnit::Withheld(UnitRefusal::StalePolicy), None)
}

// ---------- Limits: numbers near 2^64, digests of 32 different bytes ----------

/// The k-th number from the end of u64.
fn u(k: u64) -> u64 {
    u64::MAX - k
}

/// The bytes `first`, `first` + 1, ...
pub fn d(first: u8) -> Digest {
    Digest(std::array::from_fn(|i| first + i as u8))
}

/// Two digests whose first bytes ascend and whose last bytes descend.
fn low() -> Digest {
    let mut b = [0xff; 32];
    b[0] = 0;
    Digest(b)
}

fn high() -> Digest {
    let mut b = [0; 32];
    b[0] = 1;
    Digest(b)
}

/// The first and the last scalar of each width of UTF-8, those around the surrogates,
/// U+FEFF.
pub fn edges() -> Vec<char> {
    text("\0\u{7F}\u{80}\u{7FF}\u{800}\u{D7FF}\u{E000}\u{FEFF}\u{FFFF}\u{10000}\u{10FFFF}")
}

pub fn limit_entry() -> Entry {
    Entry {
        id: EvId(d(0x10)),
        rev: RevId(d(0x20)),
        rlen: Some(u(0)),
        obj: ObjId(d(0x30)),
        base: u(1),
        txt: edges(),
        cl: text("\u{10FFFF}"),
        cr: text("\0"),
        att: vec![u(2), u(3)],
        orig: OriginId(d(0x40)),
    }
}

pub fn limit_anchor() -> Anchor {
    Anchor {
        aid: AnchorId(d(0x10)),
        rev: RevId(d(0x20)),
        off: u(0),
        len: u(1),
        fac: FacId(d(0x30)),
        page: PageIdx(u(2)),
        label: edges(),
        st: AnchorStatus::Verified,
        basis: AnchorBasis {
            method: u(3),
            reviewer: Some(ReviewerId(u(4))),
            prov: OriginId(d(0x40)),
        },
    }
}

pub fn limit_manifest() -> Manifest {
    let entry = |id| Entry {
        id: EvId(id),
        ..limit_entry()
    };
    let anchor = |aid| Anchor {
        aid: AnchorId(aid),
        ..limit_anchor()
    };
    Manifest {
        schema: 1,
        entries: vec![entry(low()), entry(high())],
        anchors: vec![anchor(low()), anchor(high())],
    }
}

pub fn limit_policy() -> Policy {
    let rule = Rule {
        rid: RuleId(u(2)),
        eff: Effect::Deny,
        subj: one_of([SubjId(u(3)), SubjId(u(4))]),
        obj: one_of([RevId(d(0x10)), RevId(d(0x20))]),
        ter: one_of([TerrId(u(5))]),
        pur: one_of([PurpId(u(6))]),
        op: Op::Redistribution,
        prv: one_of([ProvId(u(7))]),
        basis: BasisId(u(8)),
        from: Time(u(9)),
        until: Time(u(10)),
    };
    let auth = AuthEntry {
        reviewer: ReviewerId(u(16)),
        key: KeyId(d(0x60)),
        proto: ProtoId(d(0x70)),
        tl: one_of([Lang(u(17))]),
        from: Time(u(18)),
        until: Time(u(19)),
        revoked: Some(Time(u(20))),
    };
    Policy {
        pid: PolicyId(digest(1)),
        iss: Time(u(0)),
        delta: u(1),
        rules: vec![rule],
        rvb: vec![(BasisId(u(11)), Time(u(12)))],
        rvo: vec![(RevId(d(0x30)), Time(u(13)))],
        rve: vec![(EvId(d(0x40)), Time(u(14)))],
        rva: vec![(AnchorId(d(0x50)), Time(u(15)))],
        auth: vec![auth],
    }
}

pub fn limit_skeleton() -> Skeleton {
    let quote = SkeletonItem::Quote(QuoteItem {
        pid: PropId(u(1)),
        ev: EvId(d(0x10)),
        off: u(2),
        len: u(3),
        preq: Some(PageRequest {
            fac: FacId(d(0x20)),
            fallback: true,
        }),
    });
    Skeleton {
        uid: UnitId(u(0)),
        items: vec![quote, unknown_item(u(4), u(5), &[0, 255])],
    }
}

pub fn limit_unit() -> ReleaseUnit {
    let quote = QuoteOut {
        pid: PropId(u(8)),
        txt: edges(),
        ev: EvId(d(0x40)),
        off: u(9),
        len: u(10),
        rev: RevId(d(0x50)),
        obj: ObjId(d(0x60)),
        orig: OriginId(d(0x70)),
        aoff: u(11),
        kid: d(0x80),
        ppid: PolicyId(d(0x90)),
        page: PageState::Verified {
            fac: FacId(d(0xA0)),
            pages: vec![PageIdx(u(13)), PageIdx(u(14))],
            anchors: vec![AnchorId(low()), AnchorId(high())],
        },
        vu: Time(u(12)),
    };
    ReleaseUnit::Released {
        header: UnitHeader {
            uid: UnitId(u(0)),
            kid: d(0x10),
            ppid: PolicyId(d(0x20)),
            c: RequestContext {
                subj: SubjId(u(1)),
                ter: TerrId(u(2)),
                pur: PurpId(u(3)),
                loc: Lang(u(4)),
                sel: Some(RevId(d(0x30))),
            },
            at: Time(u(5)),
        },
        items: vec![
            ReleaseItem::Quote {
                pid: PropId(u(6)),
                decision: Ok(quote),
            },
            ReleaseItem::Unknown {
                pid: PropId(u(7)),
                tag: u(15),
            },
        ],
    }
}

pub fn limit_origin() -> Origin {
    Origin {
        kind: OriginKind::Entry,
        method: OriginMethod::Acquisition {
            run: u(0),
            core: edges(),
            t: Time(u(1)),
        },
        source: d(0x10),
    }
}

fn limit_context() -> RequestContext {
    RequestContext {
        subj: SubjId(u(0)),
        ter: TerrId(u(1)),
        pur: PurpId(u(2)),
        loc: Lang(u(3)),
        sel: Some(RevId(d(0x20))),
    }
}

pub fn limit_request() -> QuoteRequest {
    QuoteRequest {
        rqid: d(0x10),
        c: limit_context(),
        rev: RevId(d(0x30)),
        aoff: u(4),
        len: u(5),
        preq: Some(PageRequest {
            fac: FacId(d(0x40)),
            fallback: true,
        }),
    }
}

pub fn limit_signed_unit() -> SignedUnit {
    SignedUnit {
        meta: Meta {
            rqid: d(0x10),
            c: limit_context(),
            t_s: Time(u(4)),
            ppid: PolicyId(d(0x30)),
            kid: d(0x40),
        },
        unit: limit_unit(),
        dsk: d(0x50),
        dreq: d(0x70),
        inputs: Inputs {
            dpay: d(0x60),
            d_o: d(0x80),
            d_h: d(0x90),
            d_rv: d(0xA0),
            d_x: d(0xB0),
        },
        key_id: d(0xC0),
    }
}

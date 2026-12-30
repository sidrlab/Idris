// SPDX-License-Identifier: MPL-2.0
//! The records and the sums of the scheme: the tables "Реестр типов" and "Номера
//! конструкторов" of CODEC, those of docs/specs/codec.md for `Origin` and of
//! docs/specs/signer.md for what is signed.
//!
//! The order of the fields in `record!` and `addressed!` is the order of the bytes,
//! for writing and reading at once. A field left out does not compile.

use idris_core::{
    AnchorId, BasisId, Digest, EvId, FacId, KeyId, Lang, ObjId, Op, OriginId, PageIdx, PolicyId,
    PropId, ProtoId, ProvId, PurpId, RevId, ReviewerId, RuleId, SubjId, TerrId, Time, UnitId,
};
use idris_evidence_core::{
    Anchor, AnchorBasis, AnchorStatus, AuthEntry, Effect, Entry, PageRequest, PageState, Pat,
    Policy, QuoteOut, QuoteRefusal, ReleaseItem, ReleaseUnit, RequestContext, Rule, UnitHeader,
    UnitRefusal,
};

use crate::SCHEMA;
use crate::kinds::{Decode, Encode, Reader};
use crate::origin::{Origin, OriginKind, OriginMethod};
use crate::release::{Meta, QuoteRequest, SignedUnit};

/// A type whose first field is the address of the rest: `x∖f` of CODEC is `x`
/// without it.
pub(crate) trait Addressed: Sized {
    const LABEL: &'static str;
    /// Append `enc(x∖f)`.
    fn put_rest(&self, out: &mut Vec<u8>);
    /// Take `x∖f` from the front of `r`; `address` becomes the field `f`.
    fn get_rest(address: Digest, r: &mut Reader<'_>) -> Option<Self>;
}

/// The identifiers: `dig` or `u64`, as the type inside.
macro_rules! identifiers {
    ($($name:ident)*) => {$(
        impl Encode for $name {
            fn put(&self, out: &mut Vec<u8>) {
                self.0.put(out);
            }
        }

        impl Decode for $name {
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                Some($name(Decode::get(r)?))
            }
        }
    )*};
}

/// A record that is only written.
macro_rules! written {
    ($name:ident { $($field:ident),* }) => {
        impl Encode for $name {
            fn put(&self, out: &mut Vec<u8>) {
                let $name { $($field),* } = self;
                $($field.put(out);)*
            }
        }
    };
}

/// A record that is written and read.
macro_rules! record {
    ($name:ident { $($field:ident),* }) => {
        written!($name { $($field),* });

        impl Decode for $name {
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                $(let $field = Decode::get(r)?;)*
                Some($name { $($field),* })
            }
        }
    };
}

/// A record with its label, the field of its address and that field's type.
macro_rules! addressed {
    ($label:literal $name:ident { $address:ident: $id:ident; $($field:ident),* }) => {
        impl Addressed for $name {
            const LABEL: &'static str = $label;

            fn put_rest(&self, out: &mut Vec<u8>) {
                let $name { $address: _, $($field),* } = self;
                $($field.put(out);)*
            }

            fn get_rest(address: Digest, r: &mut Reader<'_>) -> Option<Self> {
                let $address = $id(address);
                $(let $field = Decode::get(r)?;)*
                Some($name { $address, $($field),* })
            }
        }
    };
}

/// A sum without arguments, a byte.
macro_rules! numbered {
    ($name:ident { $($number:literal $variant:ident),* }) => {
        impl Encode for $name {
            fn put(&self, out: &mut Vec<u8>) {
                out.push(match self { $($name::$variant => $number),* });
            }
        }

        impl Decode for $name {
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                match r.byte()? {
                    $($number => Some($name::$variant),)*
                    _ => None,
                }
            }
        }
    };
}

identifiers!(
    AnchorId BasisId EvId FacId KeyId Lang ObjId OriginId PageIdx PolicyId PropId ProtoId ProvId
    PurpId RevId ReviewerId RuleId SubjId TerrId Time UnitId
);

// ---------- The manifest ----------

addressed! { "idris:e0:entry" Entry { id: EvId; rev, rlen, obj, base, txt, cl, cr, att, orig } }
addressed! { "idris:e0:anchor" Anchor { aid: AnchorId; rev, off, len, fac, page, label, st, basis } }
record! { AnchorBasis { method, reviewer, prov } }
numbered! { AnchorStatus { 0 Verified, 1 Candidate, 2 Unavailable } }

// In the manifest an entry and an Anchor stand with their address.
impl Encode for Entry {
    fn put(&self, out: &mut Vec<u8>) {
        self.id.put(out);
        self.put_rest(out);
    }
}

impl Encode for Anchor {
    fn put(&self, out: &mut Vec<u8>) {
        self.aid.put(out);
        self.put_rest(out);
    }
}

// ---------- The policy ----------

addressed! { "idris:e0:policy" Policy {
    pid: PolicyId; iss, delta, rules, rvb, rvo, rve, rva, auth
} }
record! { Rule { rid, eff, subj, obj, ter, pur, op, prv, basis, from, until } }
record! { AuthEntry { reviewer, key, proto, tl, from, until, revoked } }
numbered! { Effect { 0 Allow, 1 Deny } }

/// `Op::code` is the number of the scheme.
impl Encode for Op {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(self.code());
    }
}

impl Decode for Op {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Op::from_code(r.byte()?)
    }
}

impl<T: Encode> Encode for Pat<T> {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Pat::Any => out.push(0),
            Pat::OneOf(l) => {
                out.push(1);
                l.put(out);
            }
        }
    }
}

impl<T: Decode> Decode for Pat<T> {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        match r.byte()? {
            0 => Some(Pat::Any),
            1 => Some(Pat::OneOf(Decode::get(r)?)),
            _ => None,
        }
    }
}

// ---------- The skeleton; its items are in `skeleton` ----------

record! { PageRequest { fac, fallback } }

// ---------- The unit ----------

/// `Unit`: `UnitOk` or `UnitW`.
impl Encode for ReleaseUnit {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            ReleaseUnit::Released { header, items } => {
                out.push(0);
                header.put(out);
                items.put(out);
            }
            ReleaseUnit::Withheld(reason) => {
                out.push(1);
                reason.put(out);
            }
        }
    }
}

written! { UnitHeader { uid, kid, ppid, c, at } }
written! { RequestContext { subj, ter, pur, loc, sel } }

/// `Item`: its number, its `Kind` and its `Decision`. The number 1 of both, KT and DT,
/// is of a translation, which `ReleaseItem` does not have.
impl Encode for ReleaseItem {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            ReleaseItem::Quote { pid, decision } => {
                pid.put(out);
                // KQ
                out.push(0);
                match decision {
                    // DQ
                    Ok(quote) => {
                        out.push(0);
                        quote.put(out);
                    }
                    // DW
                    Err(reason) => {
                        out.push(2);
                        reason.put(out);
                    }
                }
            }
            ReleaseItem::Unknown { pid, tag } => {
                pid.put(out);
                // KX(tag), DW(unsupported_type)
                out.push(2);
                tag.put(out);
                out.extend_from_slice(&[2, 15]);
            }
        }
    }
}

written! { QuoteOut { pid, txt, ev, off, len, rev, obj, orig, aoff, kid, ppid, page, vu } }

impl Encode for PageState {
    /// `anchors` are written as they stand; `write_unit` checks their order.
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            PageState::NoClaim => out.push(0),
            PageState::Verified {
                fac,
                pages,
                anchors,
            } => {
                out.push(1);
                fac.put(out);
                pages.put(out);
                anchors.put(out);
            }
            PageState::TextOnly { fac } => {
                out.push(2);
                fac.put(out);
            }
        }
    }
}

// The numbers of `Reason`. Rust has two types for them, and in neither is the number
// of a reason its place: `invalid_context`, 4, is absent, and the refusals of a quote
// begin with 6.

impl Encode for UnitRefusal {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(match self {
            UnitRefusal::MalformedUnit => 0,
            UnitRefusal::InvalidSnapshot => 1,
            UnitRefusal::InvalidPolicy => 2,
            UnitRefusal::StalePolicy => 3,
            UnitRefusal::InvalidUnit => 5,
        });
    }
}

impl Encode for QuoteRefusal {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(match self {
            QuoteRefusal::MissingEntry => 6,
            QuoteRefusal::EvidenceRevoked => 7,
            QuoteRefusal::BadSpan => 8,
            QuoteRefusal::UnverifiedBoundary => 9,
            QuoteRefusal::ContextMismatch => 10,
            QuoteRefusal::PermissionDenied => 11,
            QuoteRefusal::PermissionUnknown => 12,
            QuoteRefusal::PermissionRevoked => 13,
            QuoteRefusal::UnverifiedPage => 14,
        });
    }
}

// ---------- What is signed ----------

/// `ns` and `schema`, the first fields of `Meta` and `ReqAPI`. The `ns` 0 is the core on
/// the device of the user (ADR-0013); a release by a server would have another number.
fn put_issuer(out: &mut Vec<u8>) {
    0u64.put(out);
    SCHEMA.put(out);
}

impl Encode for QuoteRequest {
    fn put(&self, out: &mut Vec<u8>) {
        let QuoteRequest {
            rqid,
            c,
            rev,
            aoff,
            len,
            preq,
        } = self;
        put_issuer(out);
        // The route `quote`; its own fields are those after `c`.
        out.push(0);
        rqid.put(out);
        c.put(out);
        rev.put(out);
        aoff.put(out);
        len.put(out);
        preq.put(out);
    }
}

impl Encode for Meta {
    fn put(&self, out: &mut Vec<u8>) {
        let Meta {
            rqid,
            c,
            t_s,
            ppid,
            kid,
        } = self;
        put_issuer(out);
        rqid.put(out);
        c.put(out);
        t_s.put(out);
        ppid.put(out);
        kid.put(out);
    }
}

impl Encode for SignedUnit {
    /// `unit` is written as it stands; `write_signed_unit` checks its Anchors.
    fn put(&self, out: &mut Vec<u8>) {
        let SignedUnit {
            meta,
            unit,
            dsk,
            dreq,
            inputs,
            key_id,
        } = self;
        meta.put(out);
        unit.put(out);
        dsk.put(out);
        inputs.dpay.put(out);
        dreq.put(out);
        inputs.d_o.put(out);
        inputs.d_h.put(out);
        inputs.d_rv.put(out);
        inputs.d_x.put(out);
        key_id.put(out);
    }
}

// ---------- The origin ----------

record! { Origin { kind, method, source } }
numbered! { OriginKind { 0 TextRevision, 1 FacsimileRevision, 2 Anchor, 3 Entry } }

impl Encode for OriginMethod {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            OriginMethod::PackageImport => out.push(0),
            OriginMethod::Acquisition { run, core, t } => {
                out.push(1);
                run.put(out);
                core.put(out);
                t.put(out);
            }
        }
    }
}

impl Decode for OriginMethod {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        match r.byte()? {
            0 => Some(OriginMethod::PackageImport),
            1 => Some(OriginMethod::Acquisition {
                run: Decode::get(r)?,
                core: Decode::get(r)?,
                t: Decode::get(r)?,
            }),
            _ => None,
        }
    }
}

// SPDX-License-Identifier: MPL-2.0
//! A request for one quote that every step of the gate accepts, and what a test
//! can change in it.

use idris_core::*;
use idris_evidence_core::*;

use crate::world::{World, digest, world};

pub struct Request {
    /// The manifest, the policy, the context, the moment and the boundaries.
    pub w: World,
    pub n_max: u64,
    pub sk: Option<Skeleton>,
}

impl Request {
    pub fn answer(&self) -> ReleaseUnit {
        let (w, kid) = (&self.w, digest(2));
        gate_a(w, self.n_max, kid, &w.m, &w.pi, &w.c, w.t, self.sk.as_ref())
    }

    /// The reason that withholds the whole unit, if one does.
    pub fn refusal(&self) -> Option<UnitRefusal> {
        match self.answer() {
            ReleaseUnit::Released { .. } => None,
            ReleaseUnit::Withheld(why) => Some(why),
        }
    }

    pub fn items(&mut self) -> &mut Vec<SkeletonItem> {
        &mut self.sk.as_mut().expect("a skeleton").items
    }
}

/// The quote of `world` as the only item, at most four allowed.
pub fn request() -> Request {
    let w = world();
    let items = vec![SkeletonItem::Quote(w.s)];
    Request {
        w,
        n_max: 4,
        sk: Some(Skeleton {
            uid: UnitId(9),
            items,
        }),
    }
}

/// `len` scalars of Entry 1 from `off`, no page.
pub fn quote(pid: u64, off: u64, len: u64) -> SkeletonItem {
    SkeletonItem::Quote(QuoteItem {
        pid: PropId(pid),
        off,
        len,
        ..world().s
    })
}

pub fn unknown(pid: u64, tag: u64) -> SkeletonItem {
    SkeletonItem::Unknown {
        pid: PropId(pid),
        tag,
        body: vec![],
    }
}

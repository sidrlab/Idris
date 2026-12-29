// SPDX-License-Identifier: MPL-2.0
//! What the rules of UAX #29 need to know about a scalar.

use crate::tables::{BLOCKS, INDEX};

/// Three properties of Unicode 18.0.0 in one value: Grapheme_Cluster_Break (GCB),
/// Indic_Conjunct_Break (InCB) and Extended_Pictographic. Only these 19
/// combinations occur. Where a comment names one property, the scalar has the
/// default value of the other two: GCB=Other, InCB=None, not pictographic.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Class {
    /// The default value of all three.
    Other,
    /// GCB=CR: U+000D.
    Cr,
    /// GCB=LF: U+000A.
    Lf,
    /// GCB=Control. CR and LF are not in it; the marks of direction are.
    Control,
    /// GCB=Extend, InCB=Extend: most combining marks, the Arabic ones too.
    Extend,
    /// GCB=Extend, InCB=Linker: most viramas.
    ExtendLinker,
    /// GCB=Extend: U+200C alone, the only Extend without InCB.
    Zwnj,
    /// GCB=ZWJ, InCB=Extend: U+200D.
    Zwj,
    /// GCB=SpacingMark.
    SpacingMark,
    /// GCB=Prepend: the end of ayah U+06DD, the Arabic number signs.
    Prepend,
    /// GCB=Regional_Indicator: half of a flag.
    RegionalIndicator,
    /// GCB=L, V, T, LV, LVT: Hangul; in V the vowels of Kirat Rai too.
    L,
    V,
    T,
    Lv,
    Lvt,
    /// InCB=Consonant.
    Consonant,
    /// InCB=Linker, not Extend: U+1CF5, U+1CF6, U+11A3A.
    Linker,
    /// Extended_Pictographic: emoji.
    Pictographic,
}

/// The class of `c`. Total: the table covers every scalar, `Other` is never the
/// answer of a failed lookup.
#[inline]
pub(crate) fn class(c: char) -> Class {
    let n = u32::from(c);
    let [cell, ..] = n.to_le_bytes();
    INDEX
        .get((n >> 8) as usize)
        .and_then(|&block| BLOCKS.get(usize::from(block)))
        .and_then(|block| block.get(usize::from(cell)))
        .copied()
        .unwrap_or(Class::Other)
}

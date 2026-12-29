// SPDX-License-Identifier: MPL-2.0
//! The rules GB1–GB999 of UAX #29, revision 49, for a whole text, one after the
//! other as the annex lists them. Written from the annex, not from the crate:
//! no classes joined out of several properties, no windows.

/// A scalar with its properties, as the files of Unicode 18.0.0 give them.
#[derive(Clone, Copy, Debug)]
pub struct Scalar {
    pub c: char,
    /// Grapheme_Cluster_Break.
    pub gcb: &'static str,
    /// Indic_Conjunct_Break.
    pub incb: &'static str,
    /// Extended_Pictographic.
    pub pict: bool,
}

const fn scalar(c: char, gcb: &'static str, incb: &'static str, pict: bool) -> Scalar {
    Scalar { c, gcb, incb, pict }
}

/// One scalar for each combination of the three properties that occurs.
pub const REPRESENTATIVES: [Scalar; 19] = [
    scalar('\u{0628}', "Other", "None", false),
    scalar('\u{000D}', "CR", "None", false),
    scalar('\u{000A}', "LF", "None", false),
    scalar('\u{200F}', "Control", "None", false),
    scalar('\u{064E}', "Extend", "Extend", false),
    scalar('\u{094D}', "Extend", "Linker", false),
    scalar('\u{200C}', "Extend", "None", false),
    scalar('\u{200D}', "ZWJ", "Extend", false),
    scalar('\u{0903}', "SpacingMark", "None", false),
    scalar('\u{06DD}', "Prepend", "None", false),
    scalar('\u{1F1F8}', "Regional_Indicator", "None", false),
    scalar('\u{1100}', "L", "None", false),
    scalar('\u{1160}', "V", "None", false),
    scalar('\u{11A8}', "T", "None", false),
    scalar('\u{AC00}', "LV", "None", false),
    scalar('\u{AC01}', "LVT", "None", false),
    scalar('\u{0915}', "Other", "Consonant", false),
    scalar('\u{1CF5}', "Other", "Linker", false),
    scalar('\u{1F600}', "Other", "None", true),
];

/// Is there a boundary at place `k` of the text, 0 ≤ k ≤ |text|, |text| > 0?
pub fn is_boundary(text: &[Scalar], k: usize) -> bool {
    // GB1, GB2.
    if k == 0 || k == text.len() {
        return true;
    }
    let (left, right) = text.split_at(k);
    let (a, b) = (left[left.len() - 1], right[0]);
    // GB3.
    if a.gcb == "CR" && b.gcb == "LF" {
        return false;
    }
    // GB4.
    if ["Control", "CR", "LF"].contains(&a.gcb) {
        return true;
    }
    // GB5.
    if ["Control", "CR", "LF"].contains(&b.gcb) {
        return true;
    }
    // GB6.
    if a.gcb == "L" && ["L", "V", "LV", "LVT"].contains(&b.gcb) {
        return false;
    }
    // GB7.
    if ["LV", "V"].contains(&a.gcb) && ["V", "T"].contains(&b.gcb) {
        return false;
    }
    // GB8.
    if ["LVT", "T"].contains(&a.gcb) && b.gcb == "T" {
        return false;
    }
    // GB9.
    if ["Extend", "ZWJ"].contains(&b.gcb) {
        return false;
    }
    // GB9a.
    if b.gcb == "SpacingMark" {
        return false;
    }
    // GB9b.
    if a.gcb == "Prepend" {
        return false;
    }
    // GB9c.
    if b.incb == "Consonant" {
        let linked = without_last(left, |s| s.incb == "Extend");
        if linked.last().is_some_and(|s| s.incb == "Linker") {
            return false;
        }
    }
    // GB11.
    if a.gcb == "ZWJ" && b.pict {
        let emoji = without_last(&left[..left.len() - 1], |s| s.gcb == "Extend");
        if emoji.last().is_some_and(|s| s.pict) {
            return false;
        }
    }
    // GB12, GB13: an odd number of indicators before the place.
    if b.gcb == "Regional_Indicator" {
        let rest = without_last(left, |s| s.gcb == "Regional_Indicator");
        if (left.len() - rest.len()) % 2 == 1 {
            return false;
        }
    }
    // GB999.
    true
}

/// `text` without the longest run at its end of scalars that satisfy `p`.
fn without_last(text: &[Scalar], p: impl Fn(&Scalar) -> bool) -> &[Scalar] {
    let kept = text.iter().rposition(|s| !p(s)).map_or(0, |i| i + 1);
    &text[..kept]
}

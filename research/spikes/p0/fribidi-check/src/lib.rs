//! Test-only access to GNU FriBidi; never linked into the app.
//!
//! Structural isolation is read off FriBidi's resolved levels of the probe
//! `f FSI x PDI f`, where `f` is a strong letter of the paragraph direction
//! (`a` for LTR, `ب` for RTL) and the paragraph level is `p`:
//!
//! * if the outer FSI pairs with the last PDI (BD9) and no paragraph
//!   separator ends it (X8), every character of `x` lies inside an isolate,
//!   so its level is above `p`, and the last PDI is back at `p`;
//! * if a PDI of `x` pairs with the outer FSI, that PDI is a neutral between
//!   `f` and the rest at the outer level, so it resolves to `p`;
//! * if an initiator of `x` takes the last PDI, that PDI stays inside the
//!   outer isolate, above `p`;
//! * a paragraph separator of `x` is reset to `p` (L1).
//!
//! Characters that X9 removes (embeddings, overrides, PDF, BN) are not
//! inspected: FriBidi leaves their removal to `fribidi_remove_bidi_marks`.
#![cfg(target_os = "linux")]

use std::os::raw::{c_int, c_schar};

type FriBidiChar = u32;
type FriBidiCharType = u32;
type FriBidiParType = u32;
type FriBidiLevel = c_schar;

const MASK_RTL: u32 = 0x0000_0001;
const MASK_STRONG: u32 = 0x0000_0010;
const MASK_LETTER: u32 = 0x0000_0100;
const MASK_EXPLICIT: u32 = 0x0000_1000;
const MASK_BN: u32 = 0x0010_0000;
const PAR_LTR: FriBidiParType = MASK_STRONG | MASK_LETTER;
const PAR_RTL: FriBidiParType = MASK_STRONG | MASK_LETTER | MASK_RTL;

unsafe extern "C" {
    fn fribidi_get_bidi_types(s: *const FriBidiChar, len: c_int, btypes: *mut FriBidiCharType);
    fn fribidi_get_bracket_types(
        s: *const FriBidiChar,
        len: c_int,
        types: *const FriBidiCharType,
        btypes: *mut FriBidiChar,
    );
    fn fribidi_get_par_embedding_levels_ex(
        bidi_types: *const FriBidiCharType,
        bracket_types: *const FriBidiChar,
        len: c_int,
        pbase_dir: *mut FriBidiParType,
        embedding_levels: *mut FriBidiLevel,
    ) -> FriBidiLevel;
}

/// Bidi types and resolved levels (P2–I2, L1 parts 1–3) of one paragraph.
pub fn types_and_levels(text: &[char], rtl: bool) -> (Vec<FriBidiCharType>, Vec<i8>) {
    let s: Vec<FriBidiChar> = text.iter().map(|&c| c as u32).collect();
    let n = s.len();
    let len = c_int::try_from(n).expect("short text");
    let mut types = vec![0; n];
    let mut brackets = vec![0; n];
    let mut levels = vec![0 as FriBidiLevel; n];
    let mut dir = if rtl { PAR_RTL } else { PAR_LTR };
    // SAFETY: every buffer holds exactly `n` elements, as FriBidi expects.
    let max = unsafe {
        fribidi_get_bidi_types(s.as_ptr(), len, types.as_mut_ptr());
        fribidi_get_bracket_types(s.as_ptr(), len, types.as_ptr(), brackets.as_mut_ptr());
        fribidi_get_par_embedding_levels_ex(
            types.as_ptr(),
            brackets.as_ptr(),
            len,
            &mut dir,
            levels.as_mut_ptr(),
        )
    };
    assert!(max > 0, "FriBidi failed");
    (types, levels.into_iter().map(|l| l as i8).collect())
}

/// Whether FriBidi isolates `x` structurally inside `FSI x PDI`.
pub fn structurally_isolated(x: &[char], rtl: bool) -> bool {
    let (frame, p) = if rtl { ('\u{0628}', 1) } else { ('a', 0) };
    let mut probe = vec![frame, '\u{2068}'];
    probe.extend_from_slice(x);
    probe.extend(['\u{2069}', frame]);
    let (types, lv) = types_and_levels(&probe, rtl);
    let inner = 2..2 + x.len();
    let removed = |i: usize| types[i] & (MASK_EXPLICIT | MASK_BN) != 0;
    assert_eq!(
        lv[0], p,
        "the leading frame letter is outside every isolate"
    );
    inner.clone().all(|i| removed(i) || lv[i] > p) && lv[inner.end] == p
}

// SPDX-License-Identifier: MPL-2.0
//! The class of every scalar against the files of Unicode, parsed here and not by
//! the generator of the table. The lints of the crate hold here too: no indexing,
//! `expect` or `panic!`.

use std::collections::{BTreeMap, BTreeSet};
use std::num::ParseIntError;

use sha2::{Digest, Sha256};

use crate::class::{Class, class};

const SUMS: &str = include_str!("../ucd/SHA256SUMS");
const GCB: &str = include_str!("../ucd/auxiliary/GraphemeBreakProperty.txt");
const BREAK_TEST: &str = include_str!("../ucd/auxiliary/GraphemeBreakTest.txt");
const DERIVED: &str = include_str!("../ucd/DerivedCoreProperties.txt");
const EMOJI: &str = include_str!("../ucd/emoji/emoji-data.txt");

#[test]
fn the_files_have_the_recorded_sums() {
    let files = [
        ("auxiliary/GraphemeBreakProperty.txt", GCB),
        ("auxiliary/GraphemeBreakTest.txt", BREAK_TEST),
        ("DerivedCoreProperties.txt", DERIVED),
        ("emoji/emoji-data.txt", EMOJI),
    ];
    let sums = files.map(|(path, text)| {
        let sum = Sha256::digest(text);
        let hex: String = sum.iter().map(|byte| format!("{byte:02x}")).collect();
        format!("{hex}  {path}")
    });
    let recorded: Vec<&str> = SUMS.lines().filter(|l| !l.starts_with('#')).collect();
    assert_eq!(recorded, sums);
}

type Line<'a> = (std::ops::RangeInclusive<u32>, Vec<&'a str>);

/// The lines `first..last ; field ; ... # comment` of a file: the code points and
/// the fields after them.
fn lines(text: &str) -> Result<Vec<Line<'_>>, ParseIntError> {
    text.lines()
        .map(|line| line.split('#').next().unwrap_or_default().trim())
        .filter(|data| !data.is_empty())
        .map(|data| {
            let (range, fields) = data.split_once(';').unwrap_or((data, ""));
            let (first, last) = range.split_once("..").unwrap_or((range, range));
            let first = u32::from_str_radix(first.trim(), 16)?;
            let last = u32::from_str_radix(last.trim(), 16)?;
            Ok((first..=last, fields.split(';').map(str::trim).collect()))
        })
        .collect()
}

/// `None` for a combination of the properties that no class stands for.
fn class_of(gcb: &str, incb: &str, pictographic: bool) -> Option<Class> {
    Some(match (gcb, incb, pictographic) {
        ("Other", "None", false) => Class::Other,
        ("CR", "None", false) => Class::Cr,
        ("LF", "None", false) => Class::Lf,
        ("Control", "None", false) => Class::Control,
        ("Extend", "Extend", false) => Class::Extend,
        ("Extend", "Linker", false) => Class::ExtendLinker,
        ("Extend", "None", false) => Class::Zwnj,
        ("ZWJ", "Extend", false) => Class::Zwj,
        ("SpacingMark", "None", false) => Class::SpacingMark,
        ("Prepend", "None", false) => Class::Prepend,
        ("Regional_Indicator", "None", false) => Class::RegionalIndicator,
        ("L", "None", false) => Class::L,
        ("V", "None", false) => Class::V,
        ("T", "None", false) => Class::T,
        ("LV", "None", false) => Class::Lv,
        ("LVT", "None", false) => Class::Lvt,
        ("Other", "Consonant", false) => Class::Consonant,
        ("Other", "Linker", false) => Class::Linker,
        ("Other", "None", true) => Class::Pictographic,
        _ => return None,
    })
}

#[test]
fn every_scalar_has_the_class_of_its_three_properties() -> Result<(), ParseIntError> {
    let mut gcb = BTreeMap::new();
    for (range, fields) in lines(GCB)? {
        if let [value] = fields[..] {
            gcb.extend(range.map(|c| (c, value)));
        }
    }
    let mut incb = BTreeMap::new();
    for (range, fields) in lines(DERIVED)? {
        if let ["InCB", value] = fields[..] {
            incb.extend(range.map(|c| (c, value)));
        }
    }
    let mut pictographic = BTreeSet::new();
    for (range, fields) in lines(EMOJI)? {
        if let ["Extended_Pictographic"] = fields[..] {
            pictographic.extend(range);
        }
    }

    let scalars = '\0'..=char::MAX;
    assert_eq!(scalars.clone().count(), 1_112_064);
    for c in scalars {
        let n = u32::from(c);
        let expected = class_of(
            gcb.get(&n).copied().unwrap_or("Other"),
            incb.get(&n).copied().unwrap_or("None"),
            pictographic.contains(&n),
        );
        assert_eq!(Some(class(c)), expected, "U+{n:04X}");
    }
    Ok(())
}

/// The scalars that A1-r5 §4 names (Decision §8.8, sufficient context).
#[test]
fn the_scalars_named_in_a1_r5_have_the_classes_it_gives() {
    let marks = ('\u{064B}'..='\u{0652}').chain(['\u{0670}']);
    let prepended =
        ('\u{0600}'..='\u{0605}').chain(['\u{06DD}', '\u{0890}', '\u{0891}', '\u{08E2}']);
    let directions = ('\u{202A}'..='\u{202E}')
        .chain('\u{2066}'..='\u{2069}')
        .chain(['\u{061C}', '\u{200E}', '\u{200F}']);
    let named = marks
        .map(|c| (c, Class::Extend))
        .chain(prepended.map(|c| (c, Class::Prepend)))
        .chain(directions.map(|c| (c, Class::Control)));
    for (c, expected) in named {
        assert_eq!(class(c), expected, "U+{:04X}", u32::from(c));
    }
}

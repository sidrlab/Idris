//! Criterion 2, for information: the text layer the PDF engine extracts from
//! the text PDF against the source text the generator typeset, page by page.
//! Whitespace runs collapse to one space (line breaks and justification are
//! layout, not text); everything else counts.

use std::collections::BTreeMap;

#[derive(Debug, PartialEq, Eq)]
pub struct PageDiff {
    pub page: usize,
    /// First differing char in the normalized texts.
    pub at: usize,
    /// Up to 8 chars before and 12 from the difference.
    pub source: String,
    pub extracted: String,
}

#[derive(Debug)]
pub struct Report {
    pub pages: usize,
    /// Pages whose normalized texts are equal.
    pub equal: usize,
    pub source_chars: usize,
    pub extracted_chars: usize,
    /// Chars the extraction lacks or adds, over all pages, by count (most
    /// first), then by char.
    pub missing: Vec<(char, usize)>,
    pub extra: Vec<(char, usize)>,
    /// The first `max_diffs` unequal pages.
    pub diffs: Vec<PageDiff>,
}

/// Whitespace runs to one space, trimmed.
pub fn normalize(s: &str) -> Vec<char> {
    s.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .chars()
        .collect()
}

fn context(s: &[char], at: usize) -> String {
    s[at.saturating_sub(8)..(at + 12).min(s.len())]
        .iter()
        .collect()
}

fn sorted(m: BTreeMap<char, i64>, sign: i64) -> Vec<(char, usize)> {
    let mut v: Vec<(char, usize)> = m
        .into_iter()
        .filter(|&(_, n)| n * sign > 0)
        .map(|(c, n)| (c, (n * sign) as usize))
        .collect();
    v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    v
}

pub fn compare(source: &[&str], extracted: &[&str], max_diffs: usize) -> Report {
    let pages = source.len().max(extracted.len());
    let mut r = Report {
        pages,
        equal: 0,
        source_chars: 0,
        extracted_chars: 0,
        missing: vec![],
        extra: vec![],
        diffs: vec![],
    };
    // source count − extracted count, per char
    let mut balance: BTreeMap<char, i64> = BTreeMap::new();
    for p in 0..pages {
        let s = normalize(source.get(p).copied().unwrap_or(""));
        let e = normalize(extracted.get(p).copied().unwrap_or(""));
        r.source_chars += s.len();
        r.extracted_chars += e.len();
        for &c in &s {
            *balance.entry(c).or_default() += 1;
        }
        for &c in &e {
            *balance.entry(c).or_default() -= 1;
        }
        if s == e {
            r.equal += 1;
        } else if r.diffs.len() < max_diffs {
            let at = s.iter().zip(&e).take_while(|(a, b)| a == b).count();
            r.diffs.push(PageDiff {
                page: p,
                at,
                source: context(&s, at),
                extracted: context(&e, at),
            });
        }
    }
    r.missing = sorted(balance.clone(), 1);
    r.extra = sorted(balance, -1);
    r
}

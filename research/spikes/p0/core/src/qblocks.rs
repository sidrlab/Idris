//! Synthetic Q-blocks of the interactive mode (#48): Quotes the owner checks
//! by hand, each shown as a block of its own with its own direction (A1-r5
//! §4, §8.8 item 2; §12). Made-up phrases, not quotations of a book. Fields
//! other than the text do not form a manifest; the display needs only `pid`
//! and `txt`.

use crate::bidi::inline_safe;
use crate::codec::{PageSt, Quote};

/// A Q-block sample and what the display should give.
pub struct Sample {
    /// What the sample checks, in Russian: the interface shows it.
    pub what: &'static str,
    /// Direction of each UAX #9 paragraph of the text by rules P2 and P3
    /// (first strong character, isolates skipped; none: ltr), worked out by
    /// hand.
    pub expect_dirs: &'static [&'static str],
    /// inline_safe(txt), the field `inl` of a QB (A1-r5 Def. 12.2).
    pub inline_safe: bool,
}

const SAMPLES: [(&str, &str, &[&str]); 7] = [
    (
        "арабский с огласовками и арабско-индийскими цифрами",
        "\u{0625}\u{0650}\u{0646}\u{0651}\u{064E} \u{0627}\u{0644}\u{0644}\u{0651}\u{064E}\u{0647}\u{064E} \u{0639}\u{064E}\u{0644}\u{0650}\u{064A}\u{0645}\u{064C} \u{0661}\u{0662}",
        &["rtl"],
    ),
    (
        "латиница со вставкой арабского",
        "al-Kit\u{0101}b (ed. 2), \u{0635} \u{0661}\u{0662}",
        &["ltr"],
    ),
    (
        "непарный PDI в начале и незакрытый RLI",
        "\u{2069}\u{0628}\u{064E}\u{062F}\u{0652}\u{0621}\u{064C} \u{2067}\u{0645}\u{064E}\u{0641}\u{0652}\u{062A}\u{064F}\u{0648}\u{062D}\u{064C} abc",
        &["rtl"],
    ),
    ("RLO без PDF", "\u{202E}abc xyz", &["ltr"]),
    (
        "изоляция до первого сильного символа",
        "\u{2066}abc\u{2069} \u{0639}\u{064E}\u{0631}\u{064E}\u{0628}\u{0650}\u{064A}\u{0651}\u{064C}",
        &["rtl"],
    ),
    (
        "два абзаца через CR LF",
        "\u{0633}\u{064E}\u{0637}\u{0652}\u{0631}\u{064C}\r\nsecond line",
        &["rtl", "ltr"],
    ),
    (
        "только цифры, сильного символа нет",
        "\u{0661}\u{0662}\u{0663} 456",
        &["ltr"],
    ),
];

/// The Q-blocks shown, in order; `pid` is the index + 1.
pub fn qblocks() -> Vec<Quote> {
    SAMPLES
        .iter()
        .enumerate()
        .map(|(i, (_, txt, _))| Quote {
            pid: i as u64 + 1,
            txt: txt.to_string(),
            ev: [0; 32],
            off: 0,
            len: txt.chars().count() as u64,
            rev: [0; 32],
            obj: [0; 32],
            orig: [0; 32],
            aoff: 0,
            kid: [0; 32],
            ppid: [0; 32],
            page: PageSt::NoClaim,
            vu: u64::MAX,
        })
        .collect()
}

pub fn samples() -> Vec<Sample> {
    SAMPLES
        .iter()
        .map(|(what, txt, dirs)| Sample {
            what,
            expect_dirs: dirs,
            inline_safe: inline_safe(txt),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::samples;

    /// inl by hand from Def. 4.3: the PDI first makes a prefix negative (2);
    /// CR LF is has_B (5); an RLO is no isolate (3).
    #[test]
    fn inline_safe_of_each_sample() {
        let got: Vec<bool> = samples().iter().map(|s| s.inline_safe).collect();
        assert_eq!(got, [true, true, false, true, true, false, true]);
    }
}

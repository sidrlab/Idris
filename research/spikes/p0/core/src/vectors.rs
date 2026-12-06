//! Synthetic round-trip set of criterion 1. Field values exercise the codec
//! only; they need not form a well-formed manifest (K1–K7 are not codec rules).

use crate::codec::{Digest, Entry, PageSt, Quote};

/// Texts of the set, each written with explicit escapes.
pub fn texts() -> Vec<String> {
    let mut t: Vec<String> = [
        "",
        "a",
        // Harakat: fatha, kasra, damma, sukun, shadda, tanwin, dagger alif.
        "\u{0643}\u{064E}\u{062A}\u{064E}\u{0628}\u{064E}",
        "\u{0645}\u{064F}\u{062F}\u{064E}\u{0631}\u{0651}\u{0650}\u{0633}\u{064C}",
        "\u{0643}\u{0650}\u{062A}\u{064E}\u{0627}\u{0628}\u{064B}\u{0627} \u{0639}\u{0650}\u{0644}\u{0652}\u{0645}\u{064D}",
        "\u{0647}\u{0670}\u{0630}\u{064E}\u{0627}",
        "\u{064E}\u{0628}", // haraka at text start
        // Lam-alif and the word with the Allah ligature in Amiri.
        "\u{0644}\u{0627} \u{0627}\u{0644}\u{0644}\u{0651}\u{064E}\u{0647}\u{0650}",
        // Direction controls, balanced and unbalanced, and marks.
        "\u{0628} \u{202A}abc\u{202C} \u{202B}\u{0644}\u{202C} \u{202D}xyz\u{202C} \u{202E}\u{0645}\u{202C}",
        "\u{2066}L\u{2069} \u{2067}\u{0631}\u{2069} \u{2068}12\u{2069} \u{200E}\u{200F}\u{061C}",
        "\u{2069}\u{0628}\u{2067}",
        "\u{202E}abc",
        // BOM at start, middle, end, alone.
        "\u{FEFF}\u{0628}",
        "\u{0628}\u{FEFF}\u{0628}",
        "\u{0628}\u{FEFF}",
        "\u{FEFF}",
        "\u{FEFF}\u{FEFF}",
        // ZWJ, ZWNJ.
        "\u{0628}\u{200D}\u{0628}",
        "\u{0645}\u{200C}\u{0627}",
        "\u{1F468}\u{200D}\u{1F469}\u{200D}\u{1F467}",
        // Scalars outside the BMP and at UTF-8 width bounds.
        "\u{10000}",
        "\u{10FFFF}",
        "\u{1EE00}\u{1EE01}\u{1F600}",
        "\u{0}\u{7F}\u{80}\u{7FF}\u{800}\u{D7FF}\u{E000}\u{FFFD}\u{FFFF}",
        // Prepend (GB9b), digits of three systems, mixed direction.
        "\u{0600}\u{0661}\u{0662}",
        "\u{06DD}\u{0661}",
        "\u{0627}\u{0644}\u{0635}\u{0641}\u{062D}\u{0629} 12 \u{0645}\u{0646} 345\u{060C} \u{0663}\u{0664} \u{06F5}\u{06F6} p. 7",
        // Line breaks.
        "\u{0628}\n\u{064E}",
        "\r\n",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let ba = "\u{0628}\u{064E}"; // 4 UTF-8 bytes
    let b = "\u{0628}"; // 2 UTF-8 bytes
    t.push(format!("{}{b}a", ba.repeat(63))); // 255 bytes
    t.push(ba.repeat(64)); // 256 bytes
    t.push(format!("{}{b}a", ba.repeat(16383))); // 65535 bytes
    t.push(ba.repeat(16384)); // 65536 bytes
    t.push("\u{1EE00}".repeat(16384)); // 65536 bytes, 32768 UTF-16 units
    t
}

const NUMS: [u64; 6] = [0, 1, (1 << 53) - 1, 1 << 53, (1 << 53) + 1, u64::MAX];

fn digest(i: usize, salt: u8) -> Digest {
    match i % 4 {
        0 => [0; 32],
        1 => [0xFF; 32],
        _ => std::array::from_fn(|k| (i as u8).wrapping_mul(31) ^ salt ^ (k as u8)),
    }
}

fn num(i: usize, k: usize) -> u64 {
    NUMS[(i + k) % NUMS.len()]
}

pub fn entries() -> Vec<Entry> {
    let t = texts();
    let n = t.len();
    (0..n)
        .map(|i| Entry {
            rev: digest(i, 1),
            rlen: match i % 3 {
                0 => None,
                1 => Some(num(i, 0)),
                _ => Some(u64::MAX),
            },
            obj: digest(i + 1, 2),
            base: num(i, 1),
            txt: t[i].clone(),
            cl: t[(i + 1) % n].clone(),
            cr: t[(i + 2) % n].clone(),
            att: match i % 3 {
                0 => vec![],
                1 => NUMS.to_vec(),
                _ => (0..1000).collect(),
            },
            orig: digest(i + 2, 3),
        })
        .collect()
}

pub fn quotes() -> Vec<Quote> {
    texts()
        .into_iter()
        .enumerate()
        .map(|(i, txt)| Quote {
            pid: num(i, 2),
            txt,
            ev: digest(i, 4),
            off: num(i, 3),
            len: num(i, 4),
            rev: digest(i + 1, 5),
            obj: digest(i + 2, 6),
            orig: digest(i + 3, 7),
            aoff: num(i, 5),
            kid: digest(i, 8),
            ppid: digest(i + 1, 9),
            page: match i % 3 {
                0 => PageSt::NoClaim,
                1 => PageSt::Verified {
                    fac: digest(i, 10),
                    pages: NUMS[..i % NUMS.len()].to_vec(),
                    anchors: (0..i % 4).map(|k| digest(i + k, 11)).collect(),
                },
                _ => PageSt::TextOnly { fac: digest(i, 12) },
            },
            vu: num(i, 0),
        })
        .collect()
}

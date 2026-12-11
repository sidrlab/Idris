//! Deterministic synthetic Arabic text: pseudo-words with harakat, the lam-alif
//! and Allah ligatures, Arabic-Indic digits and Latin inserts. Not a real text.

/// SplitMix64: small, deterministic, no dependency.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len() as u64) as usize]
    }
}

const LETTERS: [char; 28] = [
    'ا', 'ب', 'ت', 'ث', 'ج', 'ح', 'خ', 'د', 'ذ', 'ر', 'ز', 'س', 'ش', 'ص', 'ض', 'ط', 'ظ', 'ع', 'غ',
    'ف', 'ق', 'ك', 'ل', 'م', 'ن', 'ه', 'و', 'ي',
];
const HARAKAT: [char; 4] = ['\u{064E}', '\u{0650}', '\u{064F}', '\u{0652}'];
const TANWIN: [char; 3] = ['\u{064B}', '\u{064C}', '\u{064D}'];
const SHADDA: char = '\u{0651}';

pub fn word(r: &mut Rng) -> String {
    match r.below(40) {
        0 => return "\u{0627}\u{0644}\u{0644}\u{0651}\u{064E}\u{0647}\u{0650}".into(), // Allah
        1 => return "\u{0644}\u{0627}".into(),                                         // lam-alif
        2 => return arabic_indic(r.below(1000)),
        3 => return r.pick(&["ISBN", "al-Kitab", "p. 12", "ed. 2"]).to_string(),
        _ => {}
    }
    let mut w = String::new();
    if r.below(4) == 0 {
        w.push_str("\u{0627}\u{0644}"); // al-
    }
    let n = 2 + r.below(4);
    for i in 0..n {
        w.push(*r.pick(&LETTERS));
        if r.below(8) == 0 {
            w.push(SHADDA);
        }
        if i + 1 == n && r.below(5) == 0 {
            w.push(*r.pick(&TANWIN));
        } else if r.below(10) < 8 {
            w.push(*r.pick(&HARAKAT));
        }
    }
    w
}

pub fn arabic_indic(mut n: u64) -> String {
    let mut ds = Vec::new();
    loop {
        ds.push(char::from_u32(0x0660 + (n % 10) as u32).unwrap());
        n /= 10;
        if n == 0 {
            break;
        }
    }
    ds.iter().rev().collect()
}

pub fn paragraph(r: &mut Rng, words: usize) -> String {
    let mut p: Vec<String> = (0..words).map(|_| word(r)).collect();
    if let Some(last) = p.last_mut() {
        last.push('.');
    }
    p.join(" ")
}

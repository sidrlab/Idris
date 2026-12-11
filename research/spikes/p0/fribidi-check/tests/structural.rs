//! Criterion 3(г): inline_safe(x) ⟺ structural isolation of FSI x PDI
//! (A1-r5, Def. 4.3), against GNU FriBidi. Hand-analysed cases first.
#![cfg(target_os = "linux")]

use fribidi_check::structurally_isolated;

const LRI: char = '\u{2066}';
const RLI: char = '\u{2067}';
const FSI: char = '\u{2068}';
const PDI: char = '\u{2069}';
const BET: char = '\u{05D1}';

#[test]
fn hand_analysed_cases_in_both_paragraph_directions() {
    for rtl in [false, true] {
        let iso = |x: &[char]| structurally_isolated(x, rtl);
        assert!(iso(&[]));
        assert!(iso(&['a', '\u{0628}']));
        assert!(iso(&[RLI, 'a', PDI]));
        assert!(iso(&['\u{202B}', 'a'])); // RLE closed by the outer PDI (X6a)
        assert!(!iso(&[PDI]), "BD9: inner PDI pairs with the outer FSI");
        assert!(
            !iso(&[BET, PDI]),
            "visually isolated, not structurally (A1R-22)"
        );
        assert!(!iso(&[LRI, 'a']), "inner LRI takes the outer PDI");
        assert!(
            !iso(&['a', '\u{2029}', 'b']),
            "X8: paragraph separator ends the isolate"
        );
    }
}

/// Every word of length ≤ `max` over `alphabet`, compared in both paragraph
/// directions; returns (words, inline_safe words).
fn enumerate(alphabet: &[char], max: usize) -> (usize, usize) {
    let (mut total, mut safe, mut bad) = (0, 0, Vec::new());
    let mut word: Vec<usize> = Vec::new();
    loop {
        let x: Vec<char> = word.iter().map(|&i| alphabet[i]).collect();
        let s: String = x.iter().collect();
        let want = spike_core::bidi::inline_safe(&s);
        total += 1;
        safe += want as usize;
        for rtl in [false, true] {
            if structurally_isolated(&x, rtl) != want && bad.len() < 10 {
                bad.push((s.escape_unicode().to_string(), rtl, want));
            }
        }
        // Next word in length-then-lexicographic order.
        let mut k = word.len();
        loop {
            if k == 0 {
                if word.len() == max {
                    assert!(bad.is_empty(), "inline_safe ≠ FriBidi: {bad:?}");
                    return (total, safe);
                }
                word = vec![0; word.len() + 1];
                break;
            }
            k -= 1;
            word[k] += 1;
            if word[k] < alphabet.len() {
                break;
            }
            word[k] = 0;
        }
    }
}

#[test]
fn enumeration_all_classes_up_to_length_4() {
    let alphabet = [
        'a', '\u{0628}', '1', // L, AL, EN
        LRI, RLI, FSI, PDI, // isolates
        '\u{202A}', '\u{202B}', '\u{202D}', '\u{202E}', '\u{202C}', // LRE RLE LRO RLO PDF
        '\u{000A}', '\u{000D}', '\u{001C}', '\u{001D}', '\u{001E}', '\u{0085}',
        '\u{2029}', // B
        '\u{2028}', '\u{200D}', // WS, BN
    ];
    let (total, safe) = enumerate(&alphabet, 4);
    eprintln!("3(г) all classes, length ≤ 4: {total} words, {safe} inline_safe, 0 mismatches");
    assert_eq!(total, (0..=4).map(|k| 21usize.pow(k)).sum());
}

#[test]
fn enumeration_isolates_up_to_length_6() {
    let alphabet = [
        'a', '\u{0628}', LRI, RLI, FSI, PDI, '\u{202B}', '\u{202C}', '\u{2029}',
    ];
    let (total, safe) = enumerate(&alphabet, 6);
    eprintln!("3(г) isolates, length ≤ 6: {total} words, {safe} inline_safe, 0 mismatches");
    assert_eq!(total, (0..=6).map(|k| 9usize.pow(k)).sum());
}

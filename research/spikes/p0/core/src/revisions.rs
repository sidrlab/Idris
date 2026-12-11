//! Synthetic TextRevisions shown by the interface for criteria 3 and 4:
//! Arabic with harakat, Latin and digit inserts, direction controls (balanced
//! and not), marks, ligatures, ZWJ/ZWNJ, BOM, scalars outside the BMP, line
//! breaks and every other paragraph separator (Bidi_Class = B). Made-up
//! phrases, not quotations of a book.

pub fn revisions() -> Vec<String> {
    let mut v: Vec<String> = [
        // 0: harakat, Latin and digits in an Arabic sentence.
        "\u{0642}\u{064E}\u{0627}\u{0644}\u{064E} \u{0627}\u{0644}\u{0652}\u{0643}\u{064E}\u{0627}\u{062A}\u{0650}\u{0628}\u{064F} \u{0641}\u{0650}\u{064A} \u{0627}\u{0644}\u{0635}\u{0651}\u{064E}\u{0641}\u{0652}\u{062D}\u{064E}\u{0629}\u{0650} \u{0661}\u{0662} \u{0645}\u{0650}\u{0646}\u{0652} al-Kit\u{0101}b (ed. 2) \u{0625}\u{0650}\u{0646}\u{0651}\u{064E} \u{0627}\u{0644}\u{0644}\u{0651}\u{064E}\u{0647}\u{064E} \u{0639}\u{064E}\u{0644}\u{0650}\u{064A}\u{0645}\u{064C}\u{060C} \u{0648}\u{064E}\u{0644}\u{064E}\u{0627} \u{0634}\u{064E}\u{0643}\u{0651}\u{064E} 2026.",
        // 1: balanced isolates and embeddings, marks.
        "\u{0627}\u{0644}\u{0646}\u{0651}\u{064E}\u{0635}\u{0651}\u{064F} \u{2067}\u{0639}\u{064E}\u{0631}\u{064E}\u{0628}\u{0650}\u{064A}\u{0651}\u{064C}\u{2069} \u{0648}\u{064E} \u{2066}Latin text\u{2069} \u{0648}\u{064E} \u{2068}\u{0661}\u{0662}\u{0663}\u{2069} \u{062B}\u{064F}\u{0645}\u{0651}\u{064E} \u{202B}abc\u{202C} \u{0648}\u{064E} \u{202D}xyz\u{202C} \u{0648}\u{064E} \u{202A}\u{0644}\u{0627}\u{202C} \u{202E}\u{0645}\u{0646}\u{202C}\u{200F}. \u{061C}\u{200E}end",
        // 2: unbalanced controls stay inside their own block.
        "\u{2069}\u{0628}\u{064E}\u{062F}\u{0652}\u{0621}\u{064C} \u{2067}\u{0645}\u{064E}\u{0641}\u{0652}\u{062A}\u{064F}\u{0648}\u{062D}\u{064C} abc \u{202E}xyz",
        // 3: ZWJ, ZWNJ, BOM, Prepend, outside the BMP.
        "\u{FEFF}\u{0628}\u{200D}\u{0628} \u{0628}\u{200C}\u{0628} \u{0643}\u{064E}\u{0644}\u{0650}\u{0645}\u{064E}\u{0629}\u{064C}\u{FEFF} \u{0600}\u{0661}\u{0662}\u{0663} \u{1EE00}\u{1EE01} \u{1F468}\u{200D}\u{1F469}\u{200D}\u{1F467} \u{10FFFF}x",
        // 4: two paragraphs (LF) of mixed direction.
        "\u{0633}\u{064E}\u{0637}\u{0652}\u{0631}\u{064C} \u{0623}\u{064E}\u{0648}\u{0651}\u{064E}\u{0644}\u{064F}\nEnglish first, \u{062B}\u{064F}\u{0645}\u{0651}\u{064E} \u{0639}\u{064E}\u{0631}\u{064E}\u{0628}\u{0650}\u{064A}\u{0651}\u{064C} 3.14",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    // 5: a long paragraph that wraps over several lines.
    let words = [
        "\u{0643}\u{064E}\u{062A}\u{064E}\u{0628}\u{064E}",
        "\u{0627}\u{0644}\u{0652}\u{0639}\u{0650}\u{0644}\u{0652}\u{0645}\u{064E}",
        "\u{0644}\u{0627}",
        "\u{0641}\u{0650}\u{064A}",
        "\u{0661}\u{0669}\u{0668}",
        "word",
        "\u{0645}\u{064F}\u{062F}\u{064E}\u{0631}\u{0651}\u{0650}\u{0633}\u{064C}",
    ];
    v.push(
        (0..70)
            .map(|i| words[i % words.len()])
            .collect::<Vec<_>>()
            .join(" "),
    );
    // 6: every Bidi_Class = B separator of A1-r5 Def. 4.3, CR LF among them:
    // eight paragraphs of mixed direction (ui/src/text.ts).
    v.push(
        "\u{0628}\u{064E}\u{0627}\u{0628}\u{064C}\r\nLatin line\r\u{0633}\u{064E}\u{0637}\u{0652}\u{0631}\u{064C}\u{2029}line 4\u{0085}\u{0646}\u{064E}\u{0635}\u{0651}\u{064C}\u{001C}x\u{001D}\u{0628}\u{001E}end"
            .into(),
    );
    v
}

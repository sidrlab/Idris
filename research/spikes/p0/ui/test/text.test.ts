// Paragraphs of a TextRevision (text.ts), the split of the interface display.
// The separators are the Bidi_Class = B scalars of A1-r5 Def. 4.3 (has_B), the
// set inline_safe of the core uses (core/src/bidi.rs): U+000A, U+000D,
// U+001C, U+001D, U+001E, U+0085, U+2029. CR LF is one separator (UAX #9 BD8).
import { test } from "node:test";
import assert from "node:assert/strict";
import { paragraphs } from "../src/text.ts";

const B = [0x0a, 0x0d, 0x1c, 0x1d, 0x1e, 0x85, 0x2029];

test("each class B scalar ends a paragraph, and nothing else does", () => {
  for (let c = 0; c <= 0x10ffff; c++) {
    if (c >= 0xd800 && c <= 0xdfff) continue;
    const s = String.fromCodePoint(c);
    const got = paragraphs(`a${s}b`).map((p) => p.text);
    const want = B.includes(c) ? ["a", "b"] : [`a${s}b`];
    if (JSON.stringify(got) !== JSON.stringify(want)) assert.fail(`U+${c.toString(16)}: ${JSON.stringify(got)}`);
  }
});

test("CR LF is one separator; LF CR and CR CR are two", () => {
  // "ab\r\ncd": "ab" from 0, "cd" from 4 (a0 b1 CR2 LF3 c4).
  assert.deepEqual(paragraphs("ab\r\ncd"), [
    { start16: 0, text: "ab" },
    { start16: 4, text: "cd" },
  ]);
  // "a\n\rb": a0 LF1 CR2 b3 — an empty paragraph at 2 between the two.
  assert.deepEqual(paragraphs("a\n\rb"), [
    { start16: 0, text: "a" },
    { start16: 2, text: "" },
    { start16: 3, text: "b" },
  ]);
  assert.deepEqual(paragraphs("a\r\rb"), [
    { start16: 0, text: "a" },
    { start16: 2, text: "" },
    { start16: 3, text: "b" },
  ]);
});

test("offsets are UTF-16 units of the revision text", () => {
  // "\u{1EE00}\u{2029}x\r\n": 𞸀 0–1, PS 2, x 3, CR 4, LF 5; a last empty paragraph at 6.
  assert.deepEqual(paragraphs("\u{1EE00}\u{2029}x\r\n"), [
    { start16: 0, text: "\u{1EE00}" },
    { start16: 3, text: "x" },
    { start16: 6, text: "" },
  ]);
  assert.deepEqual(paragraphs(""), [{ start16: 0, text: "" }]);
});

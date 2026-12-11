// Correction of a caret offset from a hit test (caret.ts), criterion 3 (а)
// as reworded by the owner (DECISION §33): an offset the engine gives inside a
// grapheme cluster goes to the boundary of that cluster nearest to the point
// horizontally; a boundary stays as it is.
import { test } from "node:test";
import assert from "node:assert/strict";
import { snapCaret } from "../src/caret.ts";

// Revision 3 around the A32 failures (UTF-16): ب5 ZWNJ6 ب7 …; U+0600₁₉ ١20.
// Boundaries 5, 7 (ب ZWNJ is one cluster) and 19, 21 (U+0600 is Prepend).
const B = [0, 1, 4, 5, 7, 8, 19, 21, 22];

test("a boundary is kept, wherever the point is", () => {
  for (const b of B) assert.equal(snapCaret(b, B, pos(() => 1000), 0), b);
});

test("inside a cluster: the end nearest to the point", () => {
  // RTL: the logical start of the cluster is on the right.
  const xOf = pos((b) => ({ 19: 280, 21: 264 })[b] ?? null);
  assert.equal(snapCaret(20, B, xOf, 279), 19);
  assert.equal(snapCaret(20, B, xOf, 265), 21);
  // The A32 probes at offset 6 lie at x 345.33–347.24, at the left edge of ب
  // where the zero-width ZWNJ and the end 7 are.
  const zwnj = pos((b) => ({ 5: 356, 7: 345 })[b] ?? null);
  assert.equal(snapCaret(6, B, zwnj, 345.33), 7);
  assert.equal(snapCaret(6, B, zwnj, 347.24), 7);
});

test("LTR: the logical start is on the left", () => {
  const xOf = pos((b) => ({ 19: 10, 21: 30 })[b] ?? null);
  assert.equal(snapCaret(20, B, xOf, 12), 19);
  assert.equal(snapCaret(20, B, xOf, 29), 21);
});

test("a tie, or no position for either end, goes to the start", () => {
  assert.equal(snapCaret(20, B, pos(() => 50), 50), 19);
  assert.equal(snapCaret(20, B, pos(() => null), 50), 19);
});

test("an end without a position gives way to the other", () => {
  assert.equal(snapCaret(20, B, pos((b) => (b === 21 ? 0 : null)), 1000), 21);
  assert.equal(snapCaret(20, B, pos((b) => (b === 19 ? 0 : null)), 1000), 19);
});

test("the result is always an end of the cluster around the offset", () => {
  for (let off = 0; off <= 22; off++) {
    for (const px of [-100, 0, 7, 100]) {
      const got = snapCaret(off, B, (b) => b * 3, px);
      assert.ok(B.includes(got), `${off} → ${got}`);
      const lo = Math.max(...B.filter((b) => b <= off));
      const hi = Math.min(...B.filter((b) => b >= off));
      assert.ok(got === lo || got === hi, `${off} → ${got}, cluster [${lo}, ${hi}]`);
    }
  }
});

test("an offset outside the boundaries is an error", () => {
  assert.throws(() => snapCaret(23, B, pos(() => 0), 0));
  assert.throws(() => snapCaret(-1, B, pos(() => 0), 0));
  assert.throws(() => snapCaret(3, [], pos(() => 0), 0));
});

function pos(f: (b: number) => number | null): (b: number) => number | null {
  return f;
}

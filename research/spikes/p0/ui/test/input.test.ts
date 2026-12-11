// Criterion 3 by real input (#46), seam 1: the checks of the input mode.
// Expected values are worked out by hand in the comments.
import { test } from "node:test";
import assert from "node:assert/strict";
import { calibrate, checkEnds, dragPath, endOffset, focusStops, ligatures, toDriver, type PosNode } from "../src/input.ts";

test("two clicks give the map from client to driver coordinates", () => {
  // Driver clicked (250, 525) and (775, 1050); the page saw (100, 200) and
  // (300, 400). Scale (775 - 250) / (300 - 100) = 2.625 on x and
  // (1050 - 525) / (400 - 200) = 2.625 on y; offset 250 - 2.625·100 = -12.5
  // on x, 525 - 2.625·200 = 0 on y.
  const cal = calibrate(
    [{ x: 250, y: 525 }, { x: 775, y: 1050 }],
    [{ x: 100, y: 200 }, { x: 300, y: 400 }],
  );
  assert.deepEqual(cal, { sx: 2.625, dx: -12.5, sy: 2.625, dy: 0 });
  // (200, 300) → (2.625·200 - 12.5, 2.625·300) = (512.5, 787.5), rounded half up.
  assert.deepEqual(toDriver(cal, { x: 200, y: 300 }), { x: 513, y: 788 });
});

test("clicks that do not span both axes are refused", () => {
  assert.throws(() =>
    calibrate([{ x: 10, y: 10 }, { x: 20, y: 10 }], [{ x: 5, y: 5 }, { x: 10, y: 5 }]),
  );
});

// A revision "ab\ncd" shown as two blocks (text.ts): "ab" from 0, "cd" from 3.
function shown() {
  const host: PosNode = { nodeType: 1, parentNode: null, textContent: null, childNodes: [] };
  const block = (start16: number, t: string) => {
    const p: PosNode = { nodeType: 1, parentNode: host, dataset: { start16: String(start16) }, textContent: t, childNodes: [] };
    const text: PosNode = { nodeType: 3, parentNode: p, textContent: t };
    p.childNodes = [text];
    return { p, text };
  };
  const a = block(0, "ab");
  const b = block(3, "cd");
  host.childNodes = [a.p, b.p];
  return { host, a, b };
}

test("a position in a block's text is its start plus the raw offset", () => {
  const { host, b } = shown();
  assert.equal(endOffset(b.text, 1, host), 4);
});

test("a position in a block element is before or after its text", () => {
  const { host, b } = shown();
  assert.equal(endOffset(b.p, 0, host), 3);
  assert.equal(endOffset(b.p, 1, host), 5);
});

test("a position between blocks is the start of the next, or the end", () => {
  const { host } = shown();
  assert.equal(endOffset(host, 0, host), 0);
  assert.equal(endOffset(host, 1, host), 3);
  assert.equal(endOffset(host, 2, host), 5);
});

test("a position outside the shown revision has no offset", () => {
  const { host } = shown();
  const other: PosNode = { nodeType: 1, parentNode: null, textContent: "log", childNodes: [] };
  assert.equal(endOffset(other, 0, host), null);
  assert.equal(endOffset({ nodeType: 3, parentNode: other, textContent: "log" }, 1, host), null);
});

test("boundaries inside the ligatures lam-alef and Allah", () => {
  // وَلَا اللّهَ: و0 َ1 ل2 َ3 ا4 space5 ا6 ل7 ل8 ّ9 َ10 ه11 َ12, length 13.
  // Grapheme boundaries: 0 2 4 5 6 7 8 11 13.
  const text = "\u0648\u064E\u0644\u064E\u0627 \u0627\u0644\u0644\u0651\u064E\u0647\u064E";
  const b = new Set([0, 2, 4, 5, 6, 7, 8, 11, 13]);
  assert.deepEqual(ligatures(text, b), [
    { name: "lam-alef", start: 2, end: 5, inner: [4] },
    { name: "Allah", start: 6, end: 13, inner: [7, 8, 11] },
  ]);
});

test("every recorded end must be a boundary; ends outside the revision are counted", () => {
  const b = new Set([0, 2, 4]);
  const recs = [
    { anchor: 0, focus: 2 },
    { anchor: 0, focus: 3 },
    { anchor: null, focus: 4 },
  ];
  assert.deepEqual(checkEnds(recs, b), {
    ends: 5,
    unmapped: 1,
    reached: [0, 2, 4],
    bad: [{ record: 1, end: "focus", offset: 3 }],
  });
});

test("the stops of a key run are its focus offsets without repeats in a row", () => {
  const recs = [
    { anchor: 0, focus: 0 },
    { anchor: 0, focus: 2 },
    { anchor: 0, focus: 2 },
    { anchor: 0, focus: null },
    { anchor: 0, focus: 4 },
    { anchor: 0, focus: 2 },
  ];
  assert.deepEqual(focusStops(recs), [0, 2, 4, 2]);
});

test("a drag path goes along the line in client steps, in driver pixels", () => {
  const cal = { sx: 2, dx: 10, sy: 2, dy: 0 };
  // client x 1, 2, 3 at y 5 → driver x 12, 14, 16 at y 10.
  assert.deepEqual(dragPath(cal, 5, 1, 3, 1), [
    { x: 12, y: 10 },
    { x: 14, y: 10 },
    { x: 16, y: 10 },
  ]);
  assert.deepEqual(dragPath(cal, 5, 3, 1, 1), [
    { x: 16, y: 10 },
    { x: 14, y: 10 },
    { x: 12, y: 10 },
  ]);
});

test("a drag path drops points that round to the same driver pixel", () => {
  // scale 0.5: client 0, 1, 2 → 0, 0.5 → 1 (half up), 1.
  const cal = { sx: 0.5, dx: 0, sy: 1, dy: 0 };
  assert.deepEqual(dragPath(cal, 0, 0, 2, 1), [
    { x: 0, y: 0 },
    { x: 1, y: 0 },
  ]);
});

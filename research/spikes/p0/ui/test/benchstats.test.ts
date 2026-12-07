// Criterion 2, seam (в): the stage breakdown and the summary of the bench.
// Expected values are worked out by hand in the comments.
import { test } from "node:test";
import assert from "node:assert/strict";
import { decodeShare, stageMedians, stages, summarize } from "../src/benchstats.ts";

test("open run: IPC is both round trips less the Rust work", () => {
  const s = stages({
    totalMs: 120,
    openRtMs: 10,
    parseUs: 4000,
    renderRtMs: 80,
    pageUs: 1500,
    renderUs: 60000,
    copyUs: 2500,
    canvasMs: 6,
    frameMs: 20,
  });
  // parse 4 + 1.5; ipc (10 − 4) + (80 − 1.5 − 60 − 2.5) = 6 + 16;
  // other 120 − (5.5 + 60 + 2.5 + 22 + 6 + 20) = 4
  assert.deepEqual(s, { parse: 5.5, render: 60, copy: 2.5, ipc: 22, canvas: 6, frame: 20, other: 4 });
});

test("goto or zoom run: no document open", () => {
  const s = stages({
    totalMs: 100,
    renderRtMs: 70,
    pageUs: 1000,
    renderUs: 50000,
    copyUs: 2000,
    canvasMs: 5,
    frameMs: 17,
  });
  // ipc 70 − 1 − 50 − 2 = 17; other 100 − (1 + 50 + 2 + 17 + 5 + 17) = 8
  assert.deepEqual(s, { parse: 1, render: 50, copy: 2, ipc: 17, canvas: 5, frame: 17, other: 8 });
});

test("summary: under the limit is strictly less", () => {
  // sorted 300 450 999 1000 1200; 1000 ms is not under 1 s
  assert.deepEqual(summarize([300, 1200, 999, 1000, 450]), {
    n: 5,
    min: 300,
    median: 999,
    max: 1200,
    under: 3,
  });
});

test("summary: median of an even count is the mean of the middle two", () => {
  assert.deepEqual(summarize([4, 1, 3, 2], 3), { n: 4, min: 1, median: 2.5, max: 4, under: 2 });
});

test("summary of nothing", () => {
  assert.deepEqual(summarize([]), { n: 0, min: null, median: null, max: null, under: 0 });
});

test("stage medians: per stage, over the runs", () => {
  const a = { parse: 1, render: 10, copy: 1, ipc: 5, canvas: 2, frame: 16, other: 0 };
  const b = { parse: 3, render: 30, copy: 1, ipc: 7, canvas: 2, frame: 17, other: 1 };
  const c = { parse: 2, render: 20, copy: 2, ipc: 6, canvas: 4, frame: 33, other: 2 };
  assert.deepEqual(stageMedians([a, b, c]), {
    parse: 2,
    render: 20,
    copy: 1,
    ipc: 6,
    canvas: 2,
    frame: 17,
    other: 1,
  });
});

test("decode share: the first render of a page less a second render of the same page", () => {
  // (89 300 − 13 100) µs = 76.2 ms: the decoded image is cached for the second
  assert.equal(decodeShare({ images: 1, coldUs: 89300, warmUs: 13100 }), 76.2);
});

test("decode share: none on a page without images", () => {
  // a text page renders faster the second time too (glyph cache), not decode
  assert.equal(decodeShare({ images: 0, coldUs: 5200, warmUs: 2600 }), 0);
});

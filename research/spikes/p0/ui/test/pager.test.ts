// The page and zoom steps of the PDF page in the interactive mode (pager.ts).
import { test } from "node:test";
import assert from "node:assert/strict";
import { pageFromInput, turnPage, zoomStep, ZOOMS } from "../src/pager.ts";

test("a turn stays inside the document", () => {
  // 500 pages, indices 0..499.
  assert.equal(turnPage(0, -1, 500), 0);
  assert.equal(turnPage(0, 1, 500), 1);
  assert.equal(turnPage(498, 1, 500), 499);
  assert.equal(turnPage(499, 1, 500), 499);
  assert.equal(turnPage(0, 1, 1), 0);
});

test("a typed page number is 1-based and clamped; anything else is refused", () => {
  assert.equal(pageFromInput("450", 500), 449);
  assert.equal(pageFromInput(" 1 ", 500), 0);
  assert.equal(pageFromInput("0", 500), 0);
  assert.equal(pageFromInput("9999", 500), 499);
  assert.equal(pageFromInput("", 500), null);
  assert.equal(pageFromInput("12a", 500), null);
  assert.equal(pageFromInput("1.5", 500), null);
  assert.equal(pageFromInput("-3", 500), null);
});

test("zoom moves one level, stays at the ends, and starts at the width", () => {
  assert.deepEqual(ZOOMS, [0.5, 0.75, 1, 1.5, 2, 3]);
  assert.equal(zoomStep(1, 1), 1.5);
  assert.equal(zoomStep(1, -1), 0.75);
  assert.equal(zoomStep(3, 1), 3);
  assert.equal(zoomStep(0.5, -1), 0.5);
});

// Criterion 2, seam (б): the interface reads the binary IPC response of a
// rendered page. The bytes are the hand-written literal of core/tests/frame.rs.
import { test } from "node:test";
import assert from "node:assert/strict";
import { decodeFrame } from "../src/frame.ts";

const FRAME = [
  0x02, 0x00, 0x00, 0x00, // width 2
  0x01, 0x00, 0x00, 0x00, // height 1
  0x04, 0x03, 0x02, 0x01, // page load 0x01020304 µs
  0x2c, 0x01, 0x00, 0x00, // render 300 µs
  0x70, 0x11, 0x01, 0x00, // copy 70000 µs
  1, 2, 3, 4, 5, 6, 7, 8,
];

test("header then RGBA rows", () => {
  const f = decodeFrame(new Uint8Array(FRAME).buffer);
  assert.equal(f.width, 2);
  assert.equal(f.height, 1);
  assert.equal(f.pageUs, 0x01020304);
  assert.equal(f.renderUs, 300);
  assert.equal(f.copyUs, 70000);
  assert.deepEqual([...f.pixels], [1, 2, 3, 4, 5, 6, 7, 8]);
  assert.ok(f.pixels instanceof Uint8ClampedArray);
});

test("a short or long pixel part is an error", () => {
  assert.throws(() => decodeFrame(new Uint8Array(FRAME.slice(0, 27)).buffer));
  assert.throws(() => decodeFrame(new Uint8Array([...FRAME, 0]).buffer));
  assert.throws(() => decodeFrame(new Uint8Array(FRAME.slice(0, 19)).buffer));
});

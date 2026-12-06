// Criterion 1, seam 1b: the interface's own codec for Entry and QuoteOut
// (A1-r5 §15). Expected bytes are the hand-written literals of the Rust test.
import { test } from "node:test";
import assert from "node:assert/strict";
import {
  DecodeError,
  EncodeError,
  decodeEntry,
  decodeQuote,
  encodeEntry,
  encodeQuote,
  type Entry,
  type Quote,
} from "../src/codec.ts";

const hex = (s: string): Uint8Array =>
  Uint8Array.from(s.replace(/\s+/g, "").match(/../g) ?? [], (h) => parseInt(h, 16));
const fill = (b: number): Uint8Array => new Uint8Array(32).fill(b);

const minimalEntry = (): Entry => ({
  rev: fill(0x11),
  rlen: 3n,
  obj: fill(0x22),
  base: 0n,
  txt: "بَ",
  cl: "",
  cr: "",
  att: [],
  orig: fill(0x33),
});

const minimalEntryBytes = (): Uint8Array =>
  hex(
    [
      "000000000000000e",
      "69647269733a65303a656e747279", // "idris:e0:entry"
      "0000000000000001", // schema
      "11".repeat(32), // rev
      "01 0000000000000003", // rlen = Some 3
      "22".repeat(32), // obj
      "0000000000000000", // base
      "0000000000000004 d8a8d98e", // txt
      "0000000000000000", // cl
      "0000000000000000", // cr
      "0000000000000000", // att
      "33".repeat(32), // orig
    ].join(""),
  );

const verifiedQuote = (): Quote => ({
  pid: 7n,
  txt: "a",
  ev: fill(0x44),
  off: 2n,
  len: 1n,
  rev: fill(0x11),
  obj: fill(0x22),
  orig: fill(0x33),
  aoff: 5n,
  kid: fill(0x55),
  ppid: fill(0x66),
  page: { kind: "Verified", fac: fill(0x77), pages: [9n], anchors: [fill(0x88)] },
  vu: 1000n,
});

const verifiedQuoteBytes = (): Uint8Array =>
  hex(
    [
      "000000000000000e",
      "69647269733a65303a71756f7465", // "idris:e0:quote"
      "0000000000000001",
      "0000000000000007", // pid
      "0000000000000001 61", // txt
      "44".repeat(32),
      "0000000000000002",
      "0000000000000001",
      "11".repeat(32),
      "22".repeat(32),
      "33".repeat(32),
      "0000000000000005",
      "55".repeat(32),
      "66".repeat(32),
      "01", // Verified
      "77".repeat(32),
      "0000000000000001 0000000000000009",
      "0000000000000001",
      "88".repeat(32),
      "00000000000003e8",
    ].join(""),
  );

test("entry encodes to the hand-written bytes and decodes back", () => {
  assert.deepEqual(encodeEntry(minimalEntry()), minimalEntryBytes());
  assert.deepEqual(decodeEntry(minimalEntryBytes()), minimalEntry());
});

test("quote encodes to the hand-written bytes and decodes back", () => {
  assert.deepEqual(encodeQuote(verifiedQuote()), verifiedQuoteBytes());
  assert.deepEqual(decodeQuote(verifiedQuoteBytes()), verifiedQuote());
});

const withText = (txt: string): Entry => ({ ...minimalEntry(), txt });

test("text starting with U+FEFF keeps it (TextDecoder strips a BOM by default)", () => {
  for (const txt of ["﻿ب", "﻿", "﻿﻿"]) {
    const b = encodeEntry(withText(txt));
    assert.equal(decodeEntry(b).txt, txt);
    assert.deepEqual(encodeEntry(decodeEntry(b)), b);
  }
});

test("a lone surrogate is not text and is not encoded", () => {
  for (const txt of ["\uD800", "a\uDC00", "\uDBFFب"]) {
    assert.throws(() => encodeEntry(withText(txt)), EncodeError);
  }
  assert.throws(() => encodeEntry({ ...minimalEntry(), base: 1n << 64n }), EncodeError);
  assert.throws(() => encodeEntry({ ...minimalEntry(), base: -1n }), EncodeError);
});

const patched = (at: number, h: string): Uint8Array => {
  const b = minimalEntryBytes();
  b.set(hex(h), at);
  return b;
};
const reason = (f: () => unknown): string => {
  try {
    f();
  } catch (e) {
    if (e instanceof DecodeError) return e.reason;
    throw e;
  }
  return "decoded";
};

test("decoder rejects non-canonical and foreign bytes", () => {
  const b = minimalEntryBytes();
  assert.equal(reason(() => decodeEntry(Uint8Array.of(...b, 0))), "Trailing");
  assert.equal(reason(() => decodeEntry(b.slice(0, 178))), "Truncated");
  assert.equal(reason(() => decodeEntry(verifiedQuoteBytes())), "Tag");
  assert.equal(reason(() => decodeEntry(patched(29, "02"))), "Schema");
  assert.equal(reason(() => decodeEntry(patched(62, "02"))), "Tag");
  assert.equal(reason(() => decodeEntry(patched(111, "0000000000000002 c0af"))), "Utf8");
  assert.equal(reason(() => decodeEntry(patched(111, "0000000000000003 eda080"))), "Utf8");
  assert.equal(reason(() => decodeEntry(patched(111, "ffffffffffffffff"))), "Truncated");
  // att count 2^40: rejected before an array of that length is made.
  assert.equal(reason(() => decodeEntry(patched(139, "0000010000000000"))), "Truncated");
  const q = verifiedQuoteBytes();
  const at = q.length - (8 + 40 + 16 + 32 + 1); // PageSt byte: before fac, pages, anchors, vu
  assert.equal(q[at], 0x01);
  q[at] = 0x03;
  assert.equal(reason(() => decodeQuote(q)), "Tag");
});

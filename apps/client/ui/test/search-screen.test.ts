// SPDX-License-Identifier: MPL-2.0
// The page as it is before the first query (docs/design/README.md): the name Idris (إدريس),
// exactly one input line, with an accessible name and a direction taken from what the reader
// types. Run: npm run test:ui.
import { readFileSync } from "node:fs";
import { test } from "node:test";
import assert from "node:assert/strict";

const html = readFileSync(new URL("../www/index.html", import.meta.url), "utf8");

test("the screen shows the name Idris and إدريس", () => {
  assert.match(html, /<h1[^>]*>[\s\S]*Idris[\s\S]*<span lang="ar" dir="rtl">إدريس<\/span>[\s\S]*<\/h1>/);
});

test("exactly one input line, a search field with an accessible name", () => {
  const inputs = html.match(/<input\b[^>]*>/g) ?? [];
  assert.equal(inputs.length, 1);
  const input = inputs[0] ?? "";
  assert.match(input, /type="search"/);
  assert.match(input, /dir="auto"/);
  assert.match(input, /aria-label="[^"]+"/);
  assert.doesNotMatch(html, /<(textarea|select|button)\b/);
});

test("the page loads only its own script and style", () => {
  assert.doesNotMatch(html, /(src|href)="(https?:)?\/\//);
});

test("nothing is kept in the window, and no string becomes markup", () => {
  const scripts = ["app", "core", "main", "tree", "words"]
    .map((name) => readFileSync(new URL(`../src/${name}.ts`, import.meta.url), "utf8"))
    .join("\n");
  assert.doesNotMatch(scripts, /localStorage|sessionStorage|indexedDB|\bcaches\b|cookie|history\.|location\b/);
  assert.doesNotMatch(scripts, /innerHTML|outerHTML|insertAdjacentHTML|document\.write|DOMParser/);
});

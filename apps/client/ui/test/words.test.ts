// SPDX-License-Identifier: MPL-2.0
// The words of the interface are those the owner has agreed to: the table «Надписи» of
// docs/specs/quote-path-examples.md.
import { readFileSync } from "node:fs";
import { test } from "node:test";
import assert from "node:assert/strict";
import { reason, words } from "../src/words.ts";

const examples = readFileSync(new URL("../../../../docs/specs/quote-path-examples.md", import.meta.url), "utf8");
const rows = (examples.split("## Надписи")[1] ?? "")
  .split("\n")
  .filter((line) => line.startsWith("| ") && !line.startsWith("| Ответ"))
  .map((line) => line.split("|").slice(1, 3).map((cell) => cell.trim()) as [string, string]);

/** Every reason has the words of the table, but for the rows of the platform `other`. */
function check(said: (name: string) => string, other: string): void {
  let checked = 0;
  for (const [names, words] of rows) {
    if (names.endsWith(other)) continue;
    for (const [, name] of names.matchAll(/`(\w+)`/g)) {
      assert.equal(said(name ?? ""), words, name);
      checked += 1;
    }
  }
  assert.equal(checked, 22);
}

test("every reason has the words of the table", () => check(reason, "Android"));

test("on Android the key store has words of its own", async () => {
  const webView = "Mozilla/5.0 (Linux; Android 13; SM-A325F; wv) AppleWebKit/537.36";
  const own = Object.getOwnPropertyDescriptor(navigator, "userAgent");
  Object.defineProperty(navigator, "userAgent", { value: webView, configurable: true });
  try {
    // With another address the module is loaded anew.
    const android = (await import("../src/words.ts?android" as string)) as { reason: typeof reason };
    check(android.reason, "Linux");
  } finally {
    if (own) Object.defineProperty(navigator, "userAgent", own);
    else delete (navigator as { userAgent?: string }).userAgent;
  }
});

test("the rows without a name", () => {
  const said = new Map(rows);
  assert.equal(words.nothing, said.get("Ничего не найдено"));
  assert.equal(words.noTexts, said.get("Ревизий 0"));
  assert.equal(words.expired, said.get("Срок показа вышел"));
  assert.equal(reason("bad_span"), said.get("Остальные **Reason**")?.replace("*имя*", "bad_span"));
});

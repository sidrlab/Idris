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

test("every reason has the words of the table", () => {
  let checked = 0;
  for (const [names, said] of rows) {
    if (names.endsWith("Android")) continue; // #104
    for (const [, name] of names.matchAll(/`(\w+)`/g)) {
      assert.equal(reason(name ?? ""), said, name);
      checked += 1;
    }
  }
  assert.equal(checked, 22);
});

test("the rows without a name", () => {
  const said = new Map(rows);
  assert.equal(words.nothing, said.get("Ничего не найдено"));
  assert.equal(words.noTexts, said.get("Ревизий 0"));
  assert.equal(words.expired, said.get("Срок показа вышел"));
  assert.equal(reason("bad_span"), said.get("Остальные **Reason**")?.replace("*имя*", "bad_span"));
});

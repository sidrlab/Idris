// SPDX-License-Identifier: MPL-2.0
// The three modes (src/app.ts) from the keys to the screen, against docs/specs/quote-path.md,
// «Интерфейс». The core and the window are fakes: the core keeps every question until the test
// answers it, the window keeps what was drawn.
import { test } from "node:test";
import assert from "node:assert/strict";
import { App } from "../src/app.ts";
import { words } from "../src/words.ts";

const REV = "ab".repeat(32);
const SOURCE = "المقدمة الآجرومية، https://example.org";
const NOON = 1_800_000_000_000;
const HOUR = 3_600_000;
const open = { kind: "open" };
const unavailable = (reason: string) => ({ kind: "unavailable", reason });
const withheld = (reason: string) => ({ kind: "withheld", reason });

function fragment(aoff: number, more = {}) {
  return { aoff, len: 5, text: `نص ${aoff}`, occurrences: [[0, 2]], page: { page: 2, labels: ["٢"] }, ...more };
}
function fragments(list: object[], more = {}) {
  return { kind: "fragments", rev: REV, source: SOURCE, fragments: list, total: list.length, until: null, ...more };
}
const ended = (revisions = 1) => ({ kind: "search_end", revisions });
const quoted = (more = {}) => ({
  kind: "quote", rev: REV, aoff: 83, len: 5, text: "فالاسم", source: SOURCE, pages: [{ page: 2, labels: ["٢"] }], until: null, ...more,
});
const drawn = (page: number, more = {}) => ({
  kind: "page", width: 1, height: 1, page: { page, labels: [] }, previous: null, next: null, until: null,
  pixels: new Uint8ClampedArray(4), ...more,
});

const settle = () => new Promise((resolve) => setImmediate(resolve));

function start(first: object = open) {
  const asked: { command: string; args: any; answer: (answers: object[]) => void }[] = [];
  let notify: (notice: any) => void = () => {};
  const core: any = {
    ask: (command: string, args: object) => new Promise((answer) => asked.push({ command, args, answer })),
    watch: (got: any) => { notify = got; },
  };
  const t = {
    now: NOON,
    screen: undefined as any,
    wake: null as number | null,
    copied: [] as string[],
    clipboard: true,
    asked,
    app: undefined as unknown as App,
    /** Answers the last question. */
    async answer(...answers: object[]) {
      const question = asked.at(-1);
      assert.ok(question);
      question.answer(answers);
      await settle();
    },
    async notify(notice: object) {
      notify(notice);
      await settle();
    },
    async press(label: string, nth = 0) {
      const button = this.all("button").filter((b: any) => text(b) === label)[nth];
      assert.ok(button, `no button «${label}» in: ${this.text()}`);
      button.press();
      await settle();
    },
    all: (tag: string) => [...t.screen.nav, ...t.screen.body].flatMap(every).filter((e: any) => e.tag === tag),
    labels: () => t.all("button").map(text),
    headings: () => t.all("h2").map(text),
    text: () => [t.screen.status, ...t.screen.body.map(text)].join("\n"),
  };
  t.app = new App(core, {
    now: () => t.now,
    width: () => 640,
    draw: (screen: any) => { t.screen = screen; },
    wake: (ms: number | null) => { t.wake = ms; },
    async copy(text: Promise<string>) {
      const given = await text;
      if (!t.clipboard) throw new Error("no clipboard");
      t.copied.push(given);
    },
  });
  notify(first);
  return t;
}
const every = (e: any): any[] => (typeof e === "string" ? [] : [e, ...e.children.flatMap(every)]);
const text = (e: any): string => (typeof e === "string" ? e : e.children.map(text).join(""));

async function found(...answers: object[]) {
  const t = start();
  t.app.search("نص");
  await t.answer(...answers);
  return t;
}
async function research(answer: object) {
  const t = await found(fragments([fragment(10), fragment(83)]), ended());
  await t.press(words.quote, 1);
  await t.answer(answer);
  return t;
}
async function reading(answer: object) {
  const t = await research(quoted());
  await t.press(words.openPage);
  await t.answer(answer);
  return t;
}

// The start

test("the reason of a closed display is seen before any command, and goes when it opens", async () => {
  const t = start({ kind: "closed", reason: "busy" });
  assert.equal(t.screen.mode, "start");
  assert.equal(t.screen.status, "Idris уже открыт. Закройте это окно.");
  await t.notify(open);
  assert.equal(t.screen.status, "");
  await t.notify({ kind: "closed", reason: "clock" });
  assert.equal(t.screen.status, "Часы устройства отстают. Проверьте дату и время.");
  assert.equal(t.asked.length, 0);
});

// Search

test("a search asks for the first portion of the query as it was typed", async () => {
  const t = start();
  t.app.search(" وحروف الخفض ");
  assert.deepEqual([t.asked[0]?.command, t.asked[0]?.args], ["search", { query: " وحروف الخفض ", next: null }]);
  assert.equal(t.screen.mode, "search");
  assert.equal(t.screen.status, words.searching);
});

test("the list says before its fragments that they are not quotes", async () => {
  const t = await found(fragments([fragment(10), fragment(83)]), ended());
  assert.deepEqual(t.headings(), ["Результаты поиска, ещё не цитаты"]);
  const seen = t.text();
  assert.ok(seen.indexOf("ещё не цитаты") < seen.indexOf("نص 10"));
  assert.ok(seen.includes(SOURCE));
  assert.ok(seen.includes("Страница файла 3, печатный номер \u2068٢\u2069"));
  assert.equal(t.screen.status, "Фрагментов: 2");
});

test("the text of a source is a block of its own, from right to left, in Arabic", async () => {
  const list = await found(fragments([fragment(10)]), ended());
  const quote = await research(quoted());
  for (const [t, sources] of [[list, ["نص 10", SOURCE]], [quote, ["فالاسم", SOURCE]]] as const) {
    const blocks = t.all("p").filter((p: any) => p.attributes.lang === "ar");
    assert.deepEqual(blocks.map(text).sort(), [...sources].sort());
    for (const block of blocks) assert.equal(block.attributes.dir, "rtl");
  }
});

test("a button never ends an item of the list outside a paragraph: a screen reader would crash WebKitGTK", async () => {
  const t = await found(fragments([fragment(10), fragment(83, { page: null })]), ended());
  const items = t.all("li");
  assert.equal(items.length, 2);
  for (const item of items) {
    const last = item.children.at(-1);
    assert.equal(last.tag, "p");
    assert.equal(text(last), words.quote);
  }
});

test("no button comes right after the list: a screen reader would crash WebKitGTK", async () => {
  const t = await found(fragments([fragment(10)], { total: 2 }), ended());
  const after = t.screen.body.slice(t.screen.body.findIndex((e: any) => e.tag === "ul") + 1);
  assert.deepEqual(after.map((e: any) => e.tag), ["hr", "button"]);
  // It is a line for the eyes: a screen reader has the list and its end.
  assert.equal(after[0].attributes["aria-hidden"], "true");
});

test("markup in the text of a source stays text", async () => {
  const evil = '<img src=x onerror="alert(1)">';
  const t = await found(fragments([fragment(10, { text: evil, occurrences: [] })]), ended());
  assert.ok(t.text().includes(evil));
  assert.equal(t.all("img").length, 0);
});

test("markup in the query goes to the core as it is, and not to the screen", async () => {
  const evil = '<img src=x onerror="alert(1)"><script>alert(1)</script>';
  const t = start();
  t.app.search(evil);
  assert.equal(t.asked[0]?.args.query, evil);
  await t.answer(fragments([]), ended());
  assert.equal(t.text(), words.nothing);
});

test("occurrences are marked by scalars, and those that overlap or touch as one", async () => {
  const t = await found(fragments([fragment(10, { text: "𐤀بجدهوزح", occurrences: [[0, 1], [2, 4], [3, 5], [5, 6], [7, 8]] })]), ended());
  assert.deepEqual(t.all("mark").map(text), ["𐤀", "جدهو", "ح"]);
  assert.ok(t.text().includes("𐤀بجدهوزح"));
});

test("nothing found, and no texts to search in, are said", async () => {
  const t = await found(fragments([]), ended());
  assert.equal(t.screen.status, "Ничего не найдено.");
  assert.deepEqual(t.screen.body, []);
  assert.equal((await found(ended(0))).screen.status, "На устройстве нет ни одного текста.");
});

test("a search that does not begin is unavailable, for its reason", async () => {
  const t = await found(unavailable("query"));
  assert.deepEqual(t.headings(), ["Недоступно"]);
  assert.ok(t.text().includes("Запрос пуст или слишком длинен."));
});

test("a search that breaks off shows none of its fragments", async () => {
  const t = await found(fragments([fragment(10)]));
  assert.deepEqual(t.headings(), ["Недоступно"]);
  assert.ok(t.text().includes("Внутренняя ошибка. Содержимое не показано."));
});

test("a text that is refused stands beside the fragments of another", async () => {
  const t = await found(unavailable("revoked"), fragments([fragment(10)]), ended(2));
  assert.deepEqual(t.headings().sort(), ["Недоступно", "Результаты поиска, ещё не цитаты"]);
  assert.ok(t.text().includes("Права на этот текст отозваны."));
});

test("the next portion is asked for from what is there, and added to it", async () => {
  const t = await found(fragments([fragment(10), fragment(20)], { total: 3 }), ended());
  await t.press(words.more);
  assert.deepEqual(t.asked[1]?.args, { query: "نص", next: { rev: REV, seen: 2 } });
  assert.ok(t.text().includes("نص 10"), "the list stays meanwhile");
  assert.equal(t.screen.status, words.searching);
  await t.answer(fragments([fragment(30)], { total: 3 }), ended());
  assert.equal(t.all("li").length, 3);
  assert.ok(!t.labels().includes(words.more));
  const first = t.all("li")[2];
  assert.equal(t.screen.focus, first.attributes.id, "the reader goes on from the first new one");
});

test("a second press for the next portion does not add it twice", async () => {
  const t = await found(fragments([fragment(10)], { total: 2 }), ended());
  await t.press(words.more);
  await t.press(words.more);
  t.asked[1]?.answer([fragments([fragment(20)], { total: 2 }), ended()]);
  await t.answer(fragments([fragment(20)], { total: 2 }), ended());
  assert.equal(t.all("li").length, 2);
});

test("a text refused in the next portion loses the fragments it had", async () => {
  const t = await found(fragments([fragment(10)], { total: 2 }), ended());
  await t.press(words.more);
  await t.answer(unavailable("revoked"), ended());
  assert.equal(t.all("li").length, 0);
  assert.ok(t.text().includes("Права на этот текст отозваны."));
});

test("the answer to a former search is not shown", async () => {
  const t = start();
  t.app.search("один");
  t.app.search("два");
  t.asked[0]?.answer([fragments([fragment(10)]), ended()]);
  await settle();
  assert.equal(t.screen.status, words.searching);
  assert.equal(t.all("li").length, 0);
});

// Research

test("the chosen fragment is quoted, with its page confirmed", async () => {
  const t = await research(quoted());
  assert.deepEqual([t.asked[1]?.command, t.asked[1]?.args], ["quote", { place: { rev: REV, aoff: 83, len: 5 }, fb: false }]);
  assert.equal(t.screen.mode, "research");
  assert.deepEqual(t.headings(), ["Найденный фрагмент"]);
  assert.ok(t.text().includes("Страница файла 3, печатный номер \u2068٢\u2069"));
  assert.deepEqual(t.labels(), ["Назад", "Открыть страницу", "Копировать с источником"]);
});

test("a refusal of the gate is named, with its reason", async () => {
  const t = await research(withheld("permission_revoked"));
  assert.deepEqual(t.headings(), ["Отказ"]);
  assert.ok(t.text().includes("Права на этот текст отозваны."));
  assert.deepEqual(t.labels(), ["Назад"]);
  assert.ok((await research(withheld("bad_span"))).text().includes("Цитату проверить не удалось. Код: bad_span"));
});

test("without a confirmed page the quote is shown only if the user asks, and says so", async () => {
  const t = await research(withheld("unverified_page"));
  assert.ok(t.text().includes("Страница этой цитаты не подтверждена."));
  await t.press("Показать без страницы");
  assert.equal(t.asked[2]?.args.fb, true);
  await t.answer(quoted({ pages: [] }));
  assert.deepEqual(t.headings(), ["Найденный фрагмент"]);
  assert.ok(t.text().includes("Страница этой цитаты не подтверждена."));
  assert.deepEqual(t.labels(), ["Назад", "Копировать с источником"]);
  await t.press("Копировать с источником");
  assert.equal(t.asked[3]?.args.fb, true);
});

test("a closed key store: what to do, and the same quote once more", async () => {
  const t = await research(unavailable("key_unavailable"));
  assert.deepEqual(t.headings(), ["Недоступно"]);
  assert.ok(t.text().includes("Откройте его, а если его нет — создайте (GNOME Keyring, KWallet)."));
  await t.press("Повторить");
  assert.deepEqual(t.asked[2]?.args, t.asked[1]?.args);
});

test("what may pass by itself can be asked for again, and nothing else", async () => {
  for (const name of ["key_unavailable", "pdf", "failed", "clock"]) {
    assert.deepEqual((await research(unavailable(name))).labels(), ["Назад", "Повторить"], name);
  }
  for (const name of ["stale", "denied", "revoked", "unknown", "missing", "place", "no_page"]) {
    assert.deepEqual((await research(unavailable(name))).labels(), ["Назад"], name);
  }
});

test("a lost key is replaced only after the user has read what that means; then the quote is asked for again", async () => {
  const t = await research(unavailable("key_lost"));
  assert.ok(t.text().includes("сохранённые цитаты будут проверены и подписаны заново"));
  assert.ok(!t.asked.some((q) => q.command === "replace_key"));
  await t.press("Создать новый ключ");
  assert.equal(t.asked[2]?.command, "replace_key");
  await t.answer({ kind: "done" });
  assert.equal(t.asked[3]?.command, "quote");
  await t.answer(quoted());
  assert.deepEqual(t.headings(), ["Найденный фрагмент"]);
});

test("a key that is not replaced leaves the reason", async () => {
  const t = await research(unavailable("key_lost"));
  await t.press("Создать новый ключ");
  await t.answer(unavailable("key_unavailable"));
  assert.ok(t.text().includes("Нет доступа к хранилищу ключей системы."));
});

test("a quote that was left while the key was replaced is not asked for", async () => {
  const t = await research(unavailable("key_lost"));
  await t.press("Создать новый ключ");
  await t.press("Назад");
  await t.answer({ kind: "done" });
  assert.deepEqual(t.asked.map((q) => q.command), ["search", "quote", "replace_key"]);
});

test("a notice while the key is replaced does not lose the quote", async () => {
  const t = await research(unavailable("key_lost"));
  await t.press("Создать новый ключ");
  const replace = t.asked[2];
  await t.notify({ kind: "changed" });
  await t.answer(unavailable("key_lost"));
  replace?.answer([{ kind: "done" }]);
  await settle();
  await t.answer(quoted());
  assert.deepEqual(t.headings(), ["Найденный фрагмент"]);
});

test("copying takes the text that the core gives now, and says that it is done", async () => {
  const t = await research(quoted());
  const body = t.screen.body;
  await t.press("Копировать с источником");
  assert.equal(t.screen.status, words.copying);
  assert.deepEqual([t.asked[2]?.command, t.asked[2]?.args], ["share", { place: { rev: REV, aoff: 83, len: 5 }, fb: false }]);
  await t.answer({ kind: "shared", text: "نص\n\nمصدر" });
  assert.deepEqual(t.copied, ["نص\n\nمصدر"]);
  assert.equal(t.screen.status, words.copied);
  assert.equal(t.screen.body, body, "the same blocks: the focus stays on the button");
});

test("a clipboard that refuses is said", async () => {
  const t = await research(quoted());
  t.clipboard = false;
  await t.press("Копировать с источником");
  await t.answer({ kind: "shared", text: "نص" });
  assert.equal(t.screen.status, words.notCopied);
});

test("a quote that is refused when it is copied is not shown any more", async () => {
  const t = await research(quoted());
  await t.press("Копировать с источником");
  await t.answer(withheld("permission_revoked"));
  assert.deepEqual(t.headings(), ["Отказ"]);
  assert.ok(!t.text().includes("فالاسم"));
  assert.deepEqual(t.copied, []);
});

test("back from the quote: the list, at the fragment that was chosen", async () => {
  const t = await research(quoted());
  await t.press("Назад");
  assert.equal(t.screen.mode, "search");
  assert.equal(t.screen.focus, t.all("li")[1].attributes.id);
  assert.equal(t.asked.length, 2, "the list is not asked for again");
});

test("an answer for a quote that was left does not come back to the screen", async () => {
  const t = await found(fragments([fragment(10)]), ended());
  await t.press(words.quote);
  assert.equal(t.screen.status, words.quoting);
  await t.press("Назад");
  await t.answer(quoted());
  assert.equal(t.screen.mode, "search");
  assert.equal(t.screen.status, "Фрагментов: 1");
});

// Reading

test("the page of the quote is opened as wide as the window, and named", async () => {
  const t = await reading(drawn(2, { page: { page: 2, labels: ["٢", "٣"] }, next: 3 }));
  assert.deepEqual([t.asked[2]?.command, t.asked[2]?.args], ["page", { rev: REV, page: 2, width: 640 }]);
  assert.equal(t.screen.mode, "reading");
  assert.deepEqual(t.headings(), ["Страница источника"]);
  assert.equal(t.screen.status, "Страница файла 3, печатный номер \u2068٢\u2069, \u2068٣\u2069");
  assert.equal(t.all("canvas")[0].picture.width, 1);
  assert.deepEqual(t.labels(), ["Назад", "Следующая"]);
});

test("the pages on both sides, as the core names them", async () => {
  const t = await reading(drawn(5, { previous: 2, next: 9 }));
  assert.deepEqual(t.labels(), ["Назад", "Предыдущая", "Следующая"]);
  await t.press("Следующая");
  assert.equal(t.asked[3]?.args.page, 9);
  assert.equal(t.all("canvas").length, 0);
  assert.ok(t.labels().includes("Следующая"), "the button that has the focus stays");
  await t.answer(drawn(9, { previous: 5 }));
  await t.press("Предыдущая");
  assert.equal(t.asked[4]?.args.page, 5);
  await t.answer(unavailable("no_page"));
  assert.ok(t.text().includes("Для этой страницы нет подтверждённой связи с текстом."));
  assert.deepEqual(t.labels(), ["Назад"]);
});

test("back from the page: the quote, and then the list", async () => {
  const t = await reading(drawn(2));
  await t.press("Назад");
  assert.deepEqual([t.screen.mode, t.headings()], ["research", ["Найденный фрагмент"]]);
  await t.press("Назад");
  assert.equal(t.screen.mode, "search");
});

test("back of the system goes the same way, and is left to the system where there is no way back", async () => {
  assert.equal(start().app.back(), false);
  const t = await reading(drawn(2));
  assert.equal(t.app.back(), true);
  assert.deepEqual([t.screen.mode, t.headings()], ["research", ["Найденный фрагмент"]]);
  assert.equal(t.app.back(), true);
  assert.equal(t.screen.mode, "search");
  assert.equal(t.screen.focus, t.all("li")[1].attributes.id);
  assert.equal(t.app.back(), false);
  assert.equal(t.screen.mode, "search");
});

// The term and the notices

test("at its moment the content goes, and the command is repeated", async () => {
  const t = await found(fragments([fragment(10)], { total: 2, until: NOON + 500 }), ended());
  assert.equal(t.wake, 500);
  t.now += 499;
  t.app.check();
  assert.equal(t.all("li").length, 1);
  t.now += 1;
  t.app.check();
  assert.equal(t.all("li").length, 0);
  assert.equal(t.screen.status, "Срок показа вышел, проверяется заново.");
  assert.deepEqual(t.asked[1]?.args, { query: "نص", next: null });
  await t.answer(unavailable("revoked"), ended());
  assert.ok(t.text().includes("Права на этот текст отозваны."));
});

test("the earliest moment of all portions counts", async () => {
  const other = "cd".repeat(32);
  const t = await found(
    fragments([fragment(10)], { until: NOON + 900, total: 2 }),
    fragments([fragment(10)], { rev: other, until: NOON + 700 }),
    fragments([fragment(10)], { rev: "ef".repeat(32) }),
    ended(3),
  );
  assert.equal(t.wake, 700);
  await t.press(words.more);
  await t.answer(fragments([fragment(20)], { total: 2, until: NOON + 300 }), ended());
  assert.equal(t.wake, 300);
  await t.press(words.quote);
  await t.answer(quoted({ until: NOON + 800 }));
  assert.equal(t.wake, 300, "also of the list that lies under the quote");
});

test("the moment of the first portion counts after a later one of the next", async () => {
  const t = await found(fragments([fragment(10)], { until: NOON + 300, total: 2 }), ended());
  await t.press(words.more);
  await t.answer(fragments([fragment(20)], { total: 2, until: NOON + 900 }), ended());
  assert.equal(t.wake, 300);
});

test("the clock is looked at each minute, for timers stand still while the device sleeps", async () => {
  const t = await found(fragments([fragment(10)], { until: NOON + 400 * 24 * HOUR }), ended());
  assert.equal(t.wake, 60_000);
  assert.equal((await found(fragments([fragment(10)]), ended())).wake, null);
});

test("content whose moment has passed on the way is not shown", async () => {
  const t = await research(quoted({ until: NOON }));
  assert.ok(!t.text().includes("فالاسم"));
  assert.equal(t.asked.at(-1)?.command, "quote");
  assert.equal(t.asked.length, 3);
});

test("what lies under the page loses its content too, and is asked for on the way back", async () => {
  const t = await found(fragments([fragment(83)], { until: NOON + 100 }), ended());
  await t.press(words.quote);
  await t.answer(quoted({ until: NOON + 2 * HOUR }));
  t.now += 100;
  t.app.check();
  assert.deepEqual(t.headings(), ["Найденный фрагмент"]);
  assert.equal(t.asked.length, 2);
  assert.equal(t.wake, 60_000, "what is gone has no moment any more");
  await t.press("Назад");
  assert.equal(t.screen.status, "Срок показа вышел, проверяется заново.");
  assert.equal(t.all("li").length, 0);
  assert.equal(t.asked[2]?.command, "search");
});

test("every notice after the first takes the content away and repeats the command", async () => {
  for (const notice of [{ kind: "changed" }, { kind: "closed", reason: "clock" }, open]) {
    const t = await reading(drawn(2));
    await t.notify(notice);
    assert.equal(t.all("canvas").length, 0);
    assert.equal(t.screen.status, "Срок показа вышел, проверяется заново.");
    assert.deepEqual(t.asked[3]?.args, t.asked[2]?.args);
    await t.answer(unavailable("clock"));
    await t.press("Назад");
    assert.equal(t.asked[4]?.command, "quote", "the quote below has lost its content too");
  }
});

test("an answer that was on its way when the notice came is not shown", async () => {
  const t = start();
  t.app.search("نص");
  await t.notify({ kind: "closed", reason: "closed" });
  t.asked[0]?.answer([fragments([fragment(10)]), ended()]);
  await settle();
  assert.equal(t.all("li").length, 0);
  await t.answer(unavailable("closed"));
  assert.ok(t.text().includes("Показ закрыт, пока не проверены права."));
});

test("a search during the start is repeated when the display opens; no term has ended", async () => {
  const t = start({ kind: "closed", reason: "starting" });
  t.app.search("نص");
  await t.answer(unavailable("starting"));
  await t.notify(open);
  assert.equal(t.screen.status, words.searching);
  await t.answer(fragments([fragment(10)]), ended());
  assert.equal(t.all("li").length, 1);
});

test("a portion of a former list is not added to the one that is asked for anew", async () => {
  const t = await found(fragments([fragment(10)], { total: 2 }), ended());
  await t.press(words.more);
  const more = t.asked[1];
  await t.notify({ kind: "changed" });
  await t.answer(fragments([fragment(10)], { total: 2 }), ended());
  more?.answer([fragments([fragment(20)], { total: 2 }), ended()]);
  await settle();
  assert.equal(t.all("li").length, 1);
});

test("a window that comes back does not repeat a question that is still open", async () => {
  const t = await research(unavailable("key_lost"));
  await t.press("Создать новый ключ");
  t.app.check();
  assert.equal(t.screen.status, words.replacing);
  assert.equal(t.asked.length, 3);
  await t.answer({ kind: "done" });
  t.app.check();
  assert.equal(t.screen.status, words.quoting);
  assert.equal(t.asked.length, 4);
});

test("a text without the query is not listed beside those that have it", async () => {
  const other = fragments([], { rev: "cd".repeat(32), source: "مصدر آخر" });
  const t = await found(fragments([fragment(10)]), other, ended(2));
  assert.ok(!t.text().includes("مصدر آخر"));
});

test("of two pages asked for one after the other the last is shown", async () => {
  const t = await reading(drawn(5, { previous: 4, next: 6 }));
  await t.press("Следующая");
  await t.press("Предыдущая");
  await t.answer(drawn(4));
  t.asked[3]?.answer([drawn(6)]);
  await settle();
  assert.equal(t.screen.status, "Страница файла 5");
});

test("a notice for a list without a term: its content goes as well", async () => {
  const t = await found(fragments([fragment(10)]), ended());
  await t.notify({ kind: "changed" });
  assert.equal(t.screen.status, words.expired);
  await t.answer(unavailable("revoked"), ended());
  await t.notify({ kind: "changed" });
  assert.equal(t.screen.status, words.searching, "a refusal has no term");
});

test("a notice while the quote is copied: the late answer does not touch what is asked for anew", async () => {
  const t = await research(quoted());
  await t.press("Копировать с источником");
  const share = t.asked[2];
  await t.notify({ kind: "changed" });
  share?.answer([unavailable("missing")]);
  await settle();
  assert.equal(t.screen.status, words.expired);
  assert.deepEqual(t.headings(), []);
});

test("the first notice does not repeat a search that came before it", async () => {
  const notices: ((notice: any) => void)[] = [];
  let asked = 0;
  const core: any = { ask: () => (asked++, new Promise(() => {})), watch: (got: any) => notices.push(got) };
  const view: any = { draw() {}, now: () => NOON, wake() {} };
  new App(core, view).search("نص");
  notices[0]?.(open);
  assert.equal(asked, 1);
  notices[0]?.(open);
  assert.equal(asked, 2);
});

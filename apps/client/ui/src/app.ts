// SPDX-License-Identifier: MPL-2.0
// The three modes of docs/specs/quote-path.md, «Интерфейс»: what each asks the core, what it shows
// and when that has to go. Nothing here touches the window, which is src/main.ts.

import { FAILED } from "./core.ts";
import type { Answer, Core, Fragment, Fragments, Notice, Picture, Place, Quote, Refusal, Until } from "./core.ts";
import { button, element, heading, line, source } from "./tree.ts";
import type { Element } from "./tree.ts";
import { count, page, reason, words } from "./words.ts";

export interface Screen {
  mode: Mode;
  nav: Element[];
  /** What is going on, or what has come out of it: read out as it changes. */
  status: string;
  /** The same array as before if nothing in it has changed. */
  body: Element[];
  /** The id of the element at which the reader goes on. */
  focus?: string;
}

type Mode = "start" | "search" | "research" | "reading";

export interface View {
  draw(screen: Screen): void;
  /** In milliseconds since 1970. */
  now(): number;
  /** Call {@link App.check} after so many milliseconds, instead of when it was asked before. */
  wake(after: number | null): void;
  /** Called while the press of the button is handled: a later call the window may refuse. */
  copy(text: Promise<string>): Promise<void>;
  /** Of a page, in pixels of the device. */
  width(): number;
}

interface Shown {
  nav?: Element[];
  status?: string;
  body: Element[];
  /** Not there if what is shown is no content of a source. */
  until?: Until;
}

/** One mode on the way to what is on the screen. */
interface Layer {
  mode: Mode;
  /** Asks the core for what the layer shows. */
  ask: () => Promise<Shown>;
  /** What the status says meanwhile. */
  pending: string;
  nav: Element[];
  status: string;
  /** `null`: taken away, and not asked for again yet. */
  body: Element[] | null;
  until: Until | undefined;
  /** Grows with every question: an answer to a former one is not shown. */
  turn: number;
  /** The id of the fragment from which the next layer was opened. */
  left?: string;
}

/** The fragments found in one text, or why there are none. */
type Group = Fragments | Refusal;

const EMPTY: Element[] = [];
const MINUTE = 60_000;
/** What may be different a moment later, without a notice. */
const PASSING = ["key_unavailable", "pdf", "failed", "clock"];

export class App {
  #core: Core;
  #view: View;
  #layers: [Layer, ...Layer[]];

  constructor(core: Core, view: View) {
    this.#core = core;
    this.#view = view;
    this.#layers = [layer("start", "", async () => ({ body: EMPTY }))];
    let first = true;
    core.watch((notice) => {
      if (this.#top.mode === "start") {
        this.#show(this.#top, { body: EMPTY, status: notice.kind === "closed" ? reason(notice.reason) : "" });
      } else if (!first) {
        this.#takeAway(() => true);
      }
      first = false;
    });
  }

  search(query: string): void {
    const list = layer("search", words.searching, async () => {
      const answers = await this.#core.ask("search", { query, next: null });
      return this.#results(list, query, groups(answers), answers.at(-1));
    });
    this.#layers = [list];
    void this.#ask(list);
  }

  /** Leave the top layer for the one under it. False, and nothing changes, if there is none. */
  back(): boolean {
    if (this.#layers.length === 1) return false;
    this.#layers.pop();
    this.#renewOrDraw(this.#top.left);
    return true;
  }

  /** Take away what must not be seen any more: for the timer, and for a window that is back. */
  check(): void {
    this.#takeAway((layer) => this.#past(layer));
  }

  #past({ until }: Layer): boolean {
    return typeof until === "number" && until <= this.#view.now();
  }

  get #top(): Layer {
    return this.#layers.at(-1) ?? this.#layers[0];
  }

  #takeAway(whether: (layer: Layer) => boolean): void {
    this.#layers.filter(whether).forEach(clear);
    this.#renewOrDraw();
  }

  /** Ask for the top layer again if it was taken away. */
  #renewOrDraw(focus?: string): void {
    const top = this.#top;
    if (top.body === null) void this.#ask(top, top.status === words.expired ? words.expired : top.pending);
    else this.#draw(focus);
  }

  async #ask(layer: Layer, status = layer.pending): Promise<void> {
    const turn = this.#wait(layer, status);
    const shown = await layer.ask();
    if (turn === layer.turn) this.#show(layer, shown);
  }

  /** Show `status` and no content, until there is an answer for this turn. */
  #wait(layer: Layer, status: string): number {
    clear(layer);
    layer.body = EMPTY;
    layer.status = status;
    this.#draw();
    return layer.turn;
  }

  #show(layer: Layer, shown: Shown, focus?: string): void {
    layer.body = shown.body;
    layer.nav = shown.nav ?? layer.nav;
    layer.status = shown.status ?? "";
    layer.until = shown.until;
    if (this.#past(layer)) clear(layer);
    this.#renewOrDraw(focus);
  }

  #draw(focus?: string): void {
    const { mode, nav, status, body } = this.#top;
    this.#view.draw({ mode, nav, status, body: body ?? EMPTY, ...(focus !== undefined && { focus }) });
    const until = earliest(this.#layers.map((layer) => layer.until ?? null));
    // Timers stand still while the device sleeps, and none is longer than 24 days.
    this.#view.wake(until === null ? null : Math.min(until - this.#view.now(), MINUTE));
  }

  #open(next: Layer): void {
    next.nav = [this.#back()];
    this.#layers.push(next);
    void this.#ask(next);
  }

  #back(): Element {
    return button(words.back, () => void this.back());
  }

  #refusal(layer: Layer, { kind, reason: name }: Refusal): Element[] {
    const actions = [];
    if (kind === "unavailable" && PASSING.includes(name)) {
      actions.push(button(words.again, () => void this.#ask(layer)));
    }
    if (name === "key_lost") actions.push(button(words.newKey, () => void this.#replaceKey(layer)));
    return [heading(kind === "withheld" ? words.withheld : words.unavailable), line(reason(name)), ...actions];
  }

  async #replaceKey(layer: Layer): Promise<void> {
    const turn = this.#wait(layer, words.replacing);
    const [answer] = await this.#core.ask("replace_key", {});
    if (answer.kind === "done") {
      // Also if a notice has had the quote asked for meanwhile: the answer may be of the old key.
      if (this.#layers.includes(layer)) void this.#ask(layer);
    } else if (turn === layer.turn) {
      this.#show(layer, { body: this.#refusal(layer, refused(answer)) });
    }
  }

  // Search

  #results(list: Layer, query: string, found: Group[], last: Answer | undefined): Shown {
    if (last?.kind !== "search_end") return { body: this.#refusal(list, refused(last)) };
    if (last.revisions === 0) return { body: EMPTY, status: words.noTexts };
    const texts = found.filter((group) => group.kind === "fragments");
    const some = texts.filter((text) => text.total > 0);
    const total = some.reduce((sum, text) => sum + text.total, 0);
    const portions = some.flatMap((text) => [
      source("attribution", text.source),
      element("ul", { role: "list" }, ...text.fragments.map((fragment) => this.#fragment(list, text.rev, fragment))),
      // The line is not only for the eyes: with a button right after the list WebKitGTK 2.54 crashes when
      // a screen reader asks for the line at the end of the last item.
      ...(text.fragments.length < text.total
        ? [
            element("hr", { "aria-hidden": "true" }),
            button(words.more, () => void this.#more(list, query, found, text)),
          ]
        : []),
    ]);
    const refusals = found.filter((group) => group.kind !== "fragments");
    return {
      body: [
        ...(some.length > 0 ? [heading(words.results), ...portions] : []),
        ...refusals.flatMap((refusal) => this.#refusal(list, refusal)),
      ],
      status: total > 0 ? count(total) : refusals.length > 0 ? "" : words.nothing,
      ...(texts.length > 0 && { until: earliest(texts.map((text) => text.until)) }),
    };
  }

  #fragment(list: Layer, rev: string, fragment: Fragment): Element {
    const { aoff, len } = fragment;
    const id = fragmentId(rev, aoff);
    return element(
      "li",
      { id, tabindex: "-1" },
      source("text", ...marked(fragment)),
      ...(fragment.page ? [line(page(fragment.page))] : []),
      // Not the last in the item by itself: in a flex `li` with another after it WebKitGTK 2.54 then
      // counts one line break too many, and crashes when a screen reader asks how the text looks.
      element(
        "p",
        {},
        button(words.quote, () => {
          list.left = id;
          this.#open(this.#quote({ rev, aoff, len }));
        }),
      ),
    );
  }

  async #more(list: Layer, query: string, found: Group[], text: Fragments): Promise<void> {
    list.status = words.searching;
    const turn = list.turn;
    this.#draw();
    const seen = text.fragments.length;
    const answers = await this.#core.ask("search", { query, next: { rev: text.rev, seen } });
    if (turn !== list.turn) return;
    const [next = refused(answers[0])] = groups(answers);
    const group =
      next.kind === "fragments"
        ? { ...next, fragments: [...text.fragments, ...next.fragments], until: earliest([text.until, next.until]) }
        : next;
    const first = next.kind === "fragments" ? next.fragments[0] : undefined;
    const all = found.map((former) => (former === text ? group : former));
    const shown = this.#results(list, query, all, { kind: "search_end", revisions: all.length });
    this.#show(list, shown, first && fragmentId(text.rev, first.aoff));
  }

  // Research

  #quote(place: Place): Layer {
    let fb = false;
    const quote = layer("research", words.quoting, async () => {
      const [answer] = await this.#core.ask("quote", { place, fb });
      if (answer.kind === "quote") return this.#quoted(quote, answer, () => ({ place, fb }));
      const body = this.#refusal(quote, refused(answer));
      if (answer.kind === "withheld" && answer.reason === "unverified_page") {
        body.push(
          button(words.withoutPage, () => {
            fb = true;
            void this.#ask(quote);
          }),
        );
      }
      return { body };
    });
    return quote;
  }

  #quoted(layer: Layer, quote: Quote, args: () => object): Shown {
    const [first] = quote.pages;
    return {
      body: [
        heading(words.found),
        source("text", quote.text),
        source("attribution", quote.source),
        ...(first ? quote.pages.map((at) => line(page(at))) : [line(reason("unverified_page"))]),
        ...(first ? [button(words.openPage, () => this.#open(this.#page(quote.rev, first.page)))] : []),
        button(words.copy, () => void this.#copy(layer, args())),
      ],
      until: quote.until,
    };
  }

  async #copy(layer: Layer, args: object): Promise<void> {
    const turn = layer.turn;
    const asked = this.#core.ask("share", args).then(([answer]) => answer);
    const copied = this.#view
      .copy(asked.then((answer) => (answer.kind === "shared" ? answer.text : Promise.reject(answer))))
      .then(() => true, () => false);
    layer.status = words.copying;
    this.#draw();
    const answer = await asked;
    const done = await copied;
    if (turn !== layer.turn) return;
    if (answer.kind === "shared") {
      layer.status = done ? words.copied : words.notCopied;
      this.#draw();
    } else {
      this.#show(layer, { body: this.#refusal(layer, refused(answer)) });
    }
  }

  // Reading

  #page(rev: string, first: number): Layer {
    let at = first;
    const reading = layer("reading", words.drawing, async () => {
      const [answer] = await this.#core.ask("page", { rev, page: at, width: this.#view.width() });
      if (answer.kind !== "page") return { nav: [this.#back()], body: this.#refusal(reading, refused(answer)) };
      const turnTo = (label: string, to: number | null) =>
        to === null
          ? []
          : [
              button(label, () => {
                at = to;
                void this.#ask(reading);
              }),
            ];
      return {
        nav: [this.#back(), ...turnTo(words.previous, answer.previous), ...turnTo(words.next, answer.next)],
        status: page(answer.page),
        body: [heading(words.picture), canvas(answer)],
        until: answer.until,
      };
    });
    return reading;
  }
}

function layer(mode: Mode, pending: string, ask: () => Promise<Shown>): Layer {
  return { mode, ask, pending, nav: EMPTY, status: "", body: EMPTY, until: undefined, turn: 0 };
}

/** Nothing of it stays, and no answer that is on its way will be shown. */
function clear(layer: Layer): void {
  if (layer.until !== undefined) layer.status = words.expired;
  layer.turn += 1;
  layer.body = null;
  layer.until = undefined;
}

/** An answer without content. Any other in its place would be an error of the core. */
function refused(answer: Answer | undefined): Refusal {
  return answer?.kind === "withheld" || answer?.kind === "unavailable" ? answer : FAILED;
}

function groups(answers: Answer[]): Group[] {
  return answers.filter((answer): answer is Group => answer.kind === "fragments" || answer.kind === "unavailable");
}

function earliest(moments: Until[]): Until {
  const given = moments.filter((until) => until !== null);
  return given.length > 0 ? Math.min(...given) : null;
}

function fragmentId(rev: string, aoff: number): string {
  return `fragment-${rev}-${aoff}`;
}

/** The text with its occurrences marked; they come in the order of the text. */
function marked({ text, occurrences }: Fragment): (Element | string)[] {
  const stretches: [number, number][] = [];
  for (const [start, end] of occurrences) {
    const last = stretches.at(-1);
    if (last && start <= last[1]) last[1] = Math.max(last[1], end);
    else stretches.push([start, end]);
  }
  const scalars = [...text];
  const cut = (from: number, to?: number) => scalars.slice(from, to).join("");
  let at = 0;
  const parts = stretches.flatMap(([start, end]) => {
    const before = cut(at, start);
    at = end;
    return [before, element("mark", {}, cut(start, end))];
  });
  return [...parts, cut(at)];
}

function canvas(picture: Picture): Element {
  return { ...element("canvas", { role: "img", "aria-label": page(picture.page) }), picture };
}

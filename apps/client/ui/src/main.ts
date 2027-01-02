// SPDX-License-Identifier: MPL-2.0
// The window: puts what src/app.ts draws on the page, and tells it what the user does. The tests
// do not reach this file, so it decides nothing that can be decided in app.ts.

import { App } from "./app.ts";
import type { Screen } from "./app.ts";
import { connect } from "./core.ts";
import type { Tauri } from "./core.ts";
import type { Element } from "./tree.ts";

const get = <T extends HTMLElement>(id: string) => document.getElementById(id) as T;
const nav = get("nav");
const status = get("status");
const content = get("content");
const query = get<HTMLInputElement>("query");

function node(element: Element | string): Node {
  if (typeof element === "string") return document.createTextNode(element);
  const made = document.createElement(element.tag);
  for (const [name, value] of Object.entries(element.attributes)) made.setAttribute(name, value);
  made.append(...element.children.map(node));
  if (element.press) made.addEventListener("click", element.press);
  if (element.picture && made instanceof HTMLCanvasElement) {
    const { pixels, width, height } = element.picture;
    made.width = width;
    made.height = height;
    made.getContext("2d")?.putImageData(new ImageData(pixels, width, height), 0, 0);
  }
  return made;
}

let drawn: Element[] | undefined;

function draw(screen: Screen): void {
  const focused = document.activeElement;
  const label = nav.contains(focused) ? focused?.textContent : undefined;
  const within = label !== undefined || content.contains(focused) || focused === status;
  document.body.dataset["mode"] = screen.mode;
  nav.replaceChildren(...screen.nav.map(node));
  if (status.textContent !== screen.status) status.textContent = screen.status;
  if (drawn !== screen.body) {
    drawn = screen.body;
    content.replaceChildren(...screen.body.map(node));
  }
  // Whoever reads with the keyboard or a screen reader goes on at the same button, or with what
  // kind of block has come, or with what is going on. The focus is not taken from the query.
  if (content.contains(document.activeElement)) return;
  const to = screen.focus ? document.getElementById(screen.focus) : null;
  const same = [...nav.children].find((button) => button.textContent === label);
  const next = to ?? (within ? (same ?? content.querySelector("h2") ?? status) : null);
  if (next instanceof HTMLElement) next.focus();
}

let timer: number | undefined;

const tauri = (window as unknown as { __TAURI_INTERNALS__: Tauri }).__TAURI_INTERNALS__;
const app = new App(connect(tauri), {
  draw,
  now: () => Date.now(),
  wake(after) {
    clearTimeout(timer);
    timer = after === null ? undefined : setTimeout(() => app.check(), after);
  },
  copy: (text) =>
    navigator.clipboard.write([
      new ClipboardItem({ "text/plain": text.then((text) => new Blob([text], { type: "text/plain" })) }),
    ]),
  width: () => Math.round(content.clientWidth * devicePixelRatio),
});

// Timers stand still in the background.
document.addEventListener("visibilitychange", () => {
  if (!document.hidden) app.check();
});

// From MainActivity.kt; what is not prevented is left to the system.
window.addEventListener("back", (event) => {
  if (app.back()) event.preventDefault();
});

get("search").addEventListener("submit", (event) => {
  event.preventDefault();
  app.search(query.value);
  status.focus();
});

// The text of a source is not copied without the source (quote-path.md, «Решения»), so it cannot
// be selected either.
for (const event of ["selectstart", "copy"]) {
  document.addEventListener(event, (event) => {
    if (event.target !== query) event.preventDefault();
  });
}

// The actions of the reading mode are seen for a while after the reader has done something.
let quiet: number | undefined;
for (const event of ["pointermove", "pointerdown", "keydown"]) {
  window.addEventListener(event, () => {
    document.body.classList.add("awake");
    clearTimeout(quiet);
    quiet = setTimeout(() => document.body.classList.remove("awake"), 3000);
  });
}

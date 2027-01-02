// SPDX-License-Identifier: MPL-2.0
// What is on the screen, as plain data: src/app.ts makes it, src/main.ts puts it into the window.
// A string is always text and never markup.

import type { Picture } from "./core.ts";

export interface Element {
  tag: string;
  attributes: Record<string, string>;
  children: (Element | string)[];
  press?: () => void;
  /** For a canvas. */
  picture?: Picture;
}

export function element(tag: string, attributes: Record<string, string>, ...children: (Element | string)[]): Element {
  return { tag, attributes, children };
}

/** What kind of block follows; it can take the focus, so that a screen reader begins with it. */
export function heading(text: string): Element {
  return element("h2", { tabindex: "-1" }, text);
}

export function line(text: string): Element {
  return element("p", {}, text);
}

/** The text of a source, apart from everything around it. */
export function source(kind: "text" | "attribution", ...children: (Element | string)[]): Element {
  return element("p", { class: kind, lang: "ar", dir: "rtl" }, ...children);
}

export function button(label: string, press: () => void): Element {
  return { ...element("button", { type: "button" }, label), press };
}

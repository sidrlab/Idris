// SPDX-License-Identifier: MPL-2.0
// The commands of the core and what they answer: docs/specs/quote-path.md, «Команды», and
// src-tauri/src/wire.rs for the form of the messages.

/** A text and a place in it, in scalars. */
export interface Place {
  rev: string;
  aoff: number;
  len: number;
}

/** A page of the file, counted from 0, and the numbers printed on it. */
export interface Page {
  page: number;
  labels: string[];
}

export interface Fragment {
  aoff: number;
  len: number;
  text: string;
  /** From and to, in scalars of `text`; they may overlap. */
  occurrences: [number, number][];
  page: Page | null;
}

/** The moment from which on content must not be seen, in milliseconds since 1970. */
export type Until = number | null;

export interface Fragments {
  kind: "fragments";
  rev: string;
  source: string;
  fragments: Fragment[];
  /** With those of the other portions. */
  total: number;
  until: Until;
}

export interface Quote extends Place {
  kind: "quote";
  text: string;
  source: string;
  pages: Page[];
  until: Until;
}

export interface Picture {
  kind: "page";
  width: number;
  height: number;
  page: Page;
  previous: number | null;
  next: number | null;
  until: Until;
  /** RGBA, row by row. */
  pixels: Uint8ClampedArray<ArrayBuffer>;
}

/** No content, and the name of the reason: of the gate, or of the core. */
export interface Refusal {
  kind: "withheld" | "unavailable";
  reason: string;
}

export type Answer =
  | Fragments
  | { kind: "search_end"; revisions: number }
  | Quote
  | Picture
  | { kind: "shared"; text: string }
  | { kind: "done" }
  | Refusal;

export type Notice = { kind: "open" } | { kind: "closed"; reason: string } | { kind: "changed" };

export type Command = "search" | "quote" | "share" | "page" | "replace_key";

export interface Core {
  /** All answers to a command, in their order; there is at least one. */
  ask(command: Command, args: object): Promise<[Answer, ...Answer[]]>;
  /** `got` is told at once whether the display is open, and then every change. */
  watch(got: (notice: Notice) => void): void;
}

/** What Tauri puts into the window; its own package @tauri-apps/api is made on the same. */
export interface Tauri {
  invoke(command: string, args: object): Promise<unknown>;
  transformCallback(callback: (message: Message) => void): number;
  unregisterCallback(id: number): void;
}

type Message = { index: number } & ({ message: unknown } | { end: true });

export const FAILED: Refusal = { kind: "unavailable", reason: "failed" };

export function connect(tauri: Tauri): Core {
  return {
    ask(command, args) {
      return new Promise((resolve) => {
        const answers: Answer[] = [];
        const channel = open(
          tauri,
          (message) => answers.push(message instanceof ArrayBuffer ? picture(message) : (message as Answer)),
          () => {
            const [first = FAILED, ...rest] = answers;
            resolve([first, ...rest]);
          },
        );
        tauri.invoke(command, { ...args, answers: channel }).catch(() => resolve([FAILED]));
      });
    },
    watch(got) {
      const channel = open(tauri, (message) => got(message as Notice), () => {});
      void tauri.invoke("watch", { answers: channel });
    },
  };
}

/**
 * A channel for a command, as its argument. Tauri gives a big message by a request of its own, so
 * the messages after it, and the end, may come before it: `index` puts them in order.
 */
function open(tauri: Tauri, got: (message: unknown) => void, ended: () => void): string {
  const early = new Map<number, Message>();
  let next = 0;
  const id = tauri.transformCallback((message) => {
    early.set(message.index, message);
    for (let turn = early.get(next); turn; turn = early.get(next)) {
      next += 1;
      if ("end" in turn) {
        tauri.unregisterCallback(id);
        ended();
      } else {
        got(turn.message);
      }
    }
  });
  return `__CHANNEL__:${id}`;
}

/** See `answer` in wire.rs. */
function picture(bytes: ArrayBuffer): Picture {
  const length = new DataView(bytes).getUint32(0, true);
  const header = JSON.parse(new TextDecoder().decode(new Uint8Array(bytes, 4, length)));
  return { ...header, pixels: new Uint8ClampedArray(bytes, 4 + length) };
}

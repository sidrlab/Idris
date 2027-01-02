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
        let count: unknown;
        const end = (all: Answer[]) => {
          tauri.unregisterCallback(id);
          const [first = FAILED, ...rest] = all;
          resolve([first, ...rest]);
        };
        const id = open(tauri, (message) => {
          answers.push(message instanceof ArrayBuffer ? picture(message) : (message as Answer));
          if (answers.length === count) end(answers);
        });
        // A big answer may come after the command has returned.
        const returned = (answered: unknown) => {
          count = answered;
          if (answers.length === count) end(answers);
        };
        tauri.invoke(command, { ...args, answers: address(id) }).then(returned, () => end([]));
      });
    },
    watch(got) {
      const id = open(tauri, (message) => got(message as Notice));
      void tauri.invoke("watch", { answers: address(id) });
    },
  };
}

/** A channel as the argument of a command. */
const address = (id: number) => `__CHANNEL__:${id}`;

/**
 * A channel for a command. Tauri gives a big message by a request of its own, so the messages after
 * it may come before it: `index` puts them in order. The `end` of Tauri tells nothing: on Android it
 * keeps every channel, and the end never comes.
 */
function open(tauri: Tauri, got: (message: unknown) => void): number {
  const early = new Map<number, Message>();
  let next = 0;
  return tauri.transformCallback((message) => {
    early.set(message.index, message);
    for (let turn = early.get(next); turn; turn = early.get(next)) {
      next += 1;
      if (!("end" in turn)) got(turn.message);
    }
  });
}

/** See `answer` in wire.rs. */
function picture(bytes: ArrayBuffer): Picture {
  const length = new DataView(bytes).getUint32(0, true);
  const header = JSON.parse(new TextDecoder().decode(new Uint8Array(bytes, 4, length)));
  return { ...header, pixels: new Uint8ClampedArray(bytes, 4 + length) };
}

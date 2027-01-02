// SPDX-License-Identifier: MPL-2.0
// The commands and their channels (src/core.ts). The fake Tauri gives messages as
// tauri 2.13.0 does: { message, index }, and on Linux { end: true, index } after the last one. On
// Android it keeps every channel, so there the end never comes. A command gives the number of its
// answers.
import { test } from "node:test";
import assert from "node:assert/strict";
import { connect } from "../src/core.ts";

type Callback = (message: object) => void;

function tauri(answer: (send: Callback, command: string, args: Record<string, unknown>) => Promise<unknown>) {
  const callbacks = new Map<number, Callback>();
  return {
    callbacks,
    transformCallback(callback: Callback) {
      callbacks.set(7, callback);
      return 7;
    },
    unregisterCallback(id: number) {
      callbacks.delete(id);
    },
    invoke(command: string, args: Record<string, unknown>) {
      const callback = callbacks.get(7);
      assert.ok(callback);
      return answer(callback, command, args);
    },
  };
}

const done = { kind: "done" };
const end = { kind: "search_end", revisions: 1 };

test("a command gets its arguments and the address of the channel", async () => {
  const calls: unknown[] = [];
  const core = connect(tauri(async (send, command, args) => {
    calls.push([command, args]);
    send({ message: done, index: 0 });
    return 1;
  }));
  await core.ask("page", { rev: "ab", page: 2, width: 600 });
  assert.deepEqual(calls, [["page", { rev: "ab", page: 2, width: 600, answers: "__CHANNEL__:7" }]]);
});

test("answers that come late are put in the order in which they were sent", async () => {
  const fake = tauri(async (send) => {
    send({ end: true, index: 2 });
    send({ message: end, index: 1 });
    send({ message: done, index: 0 });
    return 2;
  });
  assert.deepEqual(await connect(fake).ask("search", {}), [done, end]);
  assert.equal(fake.callbacks.size, 0, "the channel is closed");
});

test("the answers are not given before the last one is there", async () => {
  for (const ends of [[], [{ end: true, index: 2 }]]) {
    let late: Callback = () => {};
    const asked = connect(tauri(async (send) => {
      late = send;
      send({ message: end, index: 1 });
      ends.forEach(send);
      return 2;
    })).ask("search", {});
    const first = await Promise.race([asked, new Promise((r) => setImmediate(r, "waits"))]);
    assert.equal(first, "waits");
    late({ message: done, index: 0 });
    assert.deepEqual(await asked, [done, end]);
  }
});

test("the answers are not given before the command tells how many there are", async () => {
  let tell: (count: number) => void = () => {};
  const asked = connect(tauri((send) => {
    send({ message: done, index: 0 });
    return new Promise((r) => (tell = r));
  })).ask("search", {});
  const first = await Promise.race([asked, new Promise((r) => setImmediate(r, "waits"))]);
  assert.equal(first, "waits");
  tell(1);
  assert.deepEqual(await asked, [done]);
});

test("a command that fails, or ends without an answer, has the answer `failed`", async () => {
  const failed = [{ kind: "unavailable", reason: "failed" }];
  const refused = tauri(() => Promise.reject("no"));
  assert.deepEqual(await connect(refused).ask("quote", {}), failed);
  assert.equal(refused.callbacks.size, 0, "the channel is closed");
  const broken = tauri(async (send) => {
    send({ message: done, index: 0 });
    throw "the core has panicked";
  });
  assert.deepEqual(await connect(broken).ask("search", {}), failed, "what came before is not given");
  const silent = tauri(async () => 0);
  assert.deepEqual(await connect(silent).ask("quote", {}), failed);
});

test("a page is read from its bytes: the length, the JSON, the pixels", async () => {
  const header = new TextEncoder().encode('{"kind":"page","width":1,"height":2,"page":{"page":2,"labels":["٢"]}}');
  const bytes = new Uint8Array(4 + header.length + 8);
  new DataView(bytes.buffer).setUint32(0, header.length, true);
  bytes.set(header, 4);
  bytes.set([1, 2, 3, 4, 5, 6, 7, 8], 4 + header.length);
  const core = connect(tauri(async (send) => {
    send({ message: bytes.buffer, index: 0 });
    return 1;
  }));
  assert.deepEqual(await core.ask("page", {}), [{
    kind: "page",
    width: 1,
    height: 2,
    page: { page: 2, labels: ["٢"] },
    pixels: new Uint8ClampedArray([1, 2, 3, 4, 5, 6, 7, 8]),
  }]);
});

test("the notices of `watch` come one by one, in their order", () => {
  const got: unknown[] = [];
  const commands: string[] = [];
  let send: Callback = () => {};
  connect(tauri((callback, command) => {
    commands.push(command);
    send = callback;
    return Promise.resolve();
  })).watch((notice) => got.push(notice));
  assert.deepEqual(commands, ["watch"]);
  send({ message: { kind: "closed", reason: "starting" }, index: 0 });
  assert.equal(got.length, 1);
  send({ message: { kind: "changed" }, index: 2 });
  assert.equal(got.length, 1);
  send({ message: { kind: "open" }, index: 1 });
  assert.deepEqual(got, [{ kind: "closed", reason: "starting" }, { kind: "open" }, { kind: "changed" }]);
});

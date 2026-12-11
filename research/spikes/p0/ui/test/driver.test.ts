// Criterion 3 by real input (#46), seam 2: the host driver turns an action of
// the app's plan into xdotool arguments (Linux) and an adb shell script
// (Android). Expected commands are written out by hand.
import { test } from "node:test";
import assert from "node:assert/strict";
import { adbScript, checkInside, xdotoolArgs } from "../../input-driver.mjs";

const drag = {
  t: "drag",
  path: [
    { x: 10, y: 20 },
    { x: 11, y: 20 },
    { x: 12, y: 21 },
  ],
  hold: 700,
  pause: 4,
};

test("xdotool: a click", () => {
  assert.deepEqual(xdotoolArgs({ t: "click", x: 5, y: 6 }), ["mousemove", "--sync", "5", "6", "click", "1"]);
});

test("xdotool: a drag presses at the first point after a pause, moves, releases at the last", () => {
  assert.deepEqual(xdotoolArgs(drag), [
    "mousemove", "--sync", "10", "20", "sleep", "0.7", "mousedown", "1",
    "mousemove", "11", "20", "sleep", "0.004",
    "mousemove", "12", "21", "sleep", "0.004",
    "mouseup", "1",
  ]);
});

test("xdotool: Shift and an arrow, n times", () => {
  assert.deepEqual(xdotoolArgs({ t: "keys", key: "Left", n: 3, pause: 30 }), [
    "key", "--repeat", "3", "--repeat-delay", "30", "shift+Left",
  ]);
});

test("adb: a tap", () => {
  assert.equal(adbScript({ t: "click", x: 5, y: 6 }), "input tap 5 6");
});

test("adb: a long press held, then moved, then lifted at the last point", () => {
  assert.equal(
    adbScript(drag),
    "input motionevent DOWN 10 20; sleep 0.7; " +
      "input motionevent MOVE 11 20; input motionevent MOVE 12 21; " +
      "input motionevent UP 12 21",
  );
});

test("adb: Shift and an arrow, n times", () => {
  assert.equal(
    adbScript({ t: "keys", key: "Right", n: 2, pause: 30 }),
    "for i in $(seq 2); do input keycombination KEYCODE_SHIFT_LEFT KEYCODE_DPAD_RIGHT; done",
  );
});

test("an unknown action is refused", () => {
  assert.throws(() => xdotoolArgs({ t: "swipe" }));
  assert.throws(() => adbScript({ t: "keys", key: "Up", n: 1 }));
});

test("a point outside the safe area is refused before any input", () => {
  // Safe area x 0..99, y 10..89 (a phone: away from the status and navigation bars).
  const box = { x0: 0, y0: 10, x1: 99, y1: 89 };
  assert.doesNotThrow(() => checkInside(drag, box));
  assert.doesNotThrow(() => checkInside({ t: "keys", key: "Left", n: 1 }, box));
  assert.throws(() => checkInside({ t: "click", x: 5, y: 9 }, box));
  assert.throws(() => checkInside({ t: "click", x: 100, y: 50 }, box));
  assert.throws(() => checkInside({ ...drag, path: [...drag.path, { x: 12, y: 90 }] }, box));
});

#!/usr/bin/env node
// Criterion 3 by real input (#46): the host side of the input mode. The app
// (ui/src/inputmode.ts) writes plans input-plan-<k>.json into the folder of
// its result; this driver performs each plan by real input and answers with
// input-done-<k>.json, then the app checks the selection the input made.
//
//   node input-driver.mjs linux <folder> <window>   xdotool on $DISPLAY (X11)
//   node input-driver.mjs android <folder>          adb input; the folder on
//                                                   the phone, adb on PATH or
//                                                   in $ADB
//
// A plan is {calibrate: true}, {actions: [...]} or {end: true}. Calibration:
// the driver clicks or taps two points of its own choice inside the window
// and answers with them ({sent: [p, q]}); the app maps client coordinates to
// the driver's from where it saw the clicks. Actions, in driver pixels:
//   {t: "click", x, y}
//   {t: "drag", path: [{x, y}, ...], hold, pause}: press at the first point,
//     wait hold ms (a long press on a touch screen), move through the rest
//     (pause ms after each move, xdotool), release at the last
//   {t: "keys", key: "Left" | "Right", n, pause}: Shift+arrow n times
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const sec = (ms) => String(ms / 1000);
const KEYS = { Left: "LEFT", Right: "RIGHT" };

function checkKey(a) {
  if (!(a.key in KEYS) || !(a.n > 0)) throw new Error(`keys: ${JSON.stringify(a)}`);
}

/** Throws unless every point of the action lies in box {x0, y0, x1, y1}
 * (inclusive): no input ever lands outside the app's window, or on a phone
 * on the status or navigation bar. */
export function checkInside(a, box) {
  const pts = a.t === "click" ? [a] : a.t === "drag" ? a.path : [];
  for (const p of pts) {
    if (!(p.x >= box.x0 && p.x <= box.x1 && p.y >= box.y0 && p.y <= box.y1)) {
      throw new Error(`point ${p.x},${p.y} outside the safe area ${JSON.stringify(box)}`);
    }
  }
}

/** xdotool arguments of one action (XTEST: the input of the X server). */
export function xdotoolArgs(a) {
  switch (a.t) {
    case "click":
      return ["mousemove", "--sync", String(a.x), String(a.y), "click", "1"];
    case "drag": {
      const [first, ...rest] = a.path;
      const args = ["mousemove", "--sync", String(first.x), String(first.y), "sleep", sec(a.hold), "mousedown", "1"];
      for (const p of rest) args.push("mousemove", String(p.x), String(p.y), "sleep", sec(a.pause));
      return [...args, "mouseup", "1"];
    }
    case "keys":
      checkKey(a);
      return ["key", "--repeat", String(a.n), "--repeat-delay", String(a.pause), `shift+${a.key}`];
    default:
      throw new Error(`unknown action ${JSON.stringify(a)}`);
  }
}

/** The adb shell script of one action (input: the touch screen and the
 * keyboard of the phone's input system). */
export function adbScript(a) {
  switch (a.t) {
    case "click":
      return `input tap ${a.x} ${a.y}`;
    case "drag": {
      const first = a.path[0];
      const last = a.path[a.path.length - 1];
      const moves = a.path.slice(1).map((p) => `input motionevent MOVE ${p.x} ${p.y}; `).join("");
      return (
        `input motionevent DOWN ${first.x} ${first.y}; sleep ${sec(a.hold)}; ` +
        `${moves}input motionevent UP ${last.x} ${last.y}`
      );
    }
    case "keys":
      checkKey(a);
      return `for i in $(seq ${a.n}); do input keycombination KEYCODE_SHIFT_LEFT KEYCODE_DPAD_${KEYS[a.key]}; done`;
    default:
      throw new Error(`unknown action ${JSON.stringify(a)}`);
  }
}

/** Two calibration points inside a w × h area at (x, y). */
function calibrationPoints(x, y, w, h) {
  return [
    { x: Math.round(x + 0.3 * w), y: Math.round(y + 0.4 * h) },
    { x: Math.round(x + 0.7 * w), y: Math.round(y + 0.6 * h) },
  ];
}

/** Linux: the window. Phone: the middle 70% of the screen's height, away
 * from the status and navigation bars (the app draws edge to edge). */
const linuxBox = (x, y, w, h) => ({ x0: x, y0: y, x1: x + w - 1, y1: y + h - 1 });
const phoneBox = (w, h) => ({ x0: 0, y0: Math.ceil(0.15 * h), x1: w - 1, y1: Math.floor(0.85 * h) });

function linux(dir, win) {
  const xdo = (args) => execFileSync("xdotool", args, { encoding: "utf8" });
  return {
    read(name) {
      const f = path.join(dir, name);
      return fs.existsSync(f) ? fs.readFileSync(f, "utf8") : "";
    },
    write(name, s) {
      const f = path.join(dir, name);
      fs.writeFileSync(`${f}.part`, s);
      fs.renameSync(`${f}.part`, f);
    },
    run: (a) => xdo(xdotoolArgs(a)),
    geometry() {
      const g = Object.fromEntries(
        xdo(["getwindowgeometry", "--shell", win]).trim().split("\n").map((l) => l.split("=")),
      );
      return { points: calibrationPoints(+g.X, +g.Y, +g.WIDTH, +g.HEIGHT), box: linuxBox(+g.X, +g.Y, +g.WIDTH, +g.HEIGHT) };
    },
  };
}

function android(dir) {
  const bin = process.env.ADB || "adb";
  const adb = (script) => execFileSync(bin, ["shell", script], { encoding: "utf8", maxBuffer: 1 << 26 });
  // The A32 drops off USB now and then: reads and writes of the protocol
  // files wait for it (up to 120 s) and run again; an input action does not,
  // since half of a gesture may have reached the phone.
  const again = (script) => {
    for (let k = 0; ; k++) {
      try {
        return adb(script);
      } catch (e) {
        if (k >= 2 || !/no devices|device offline|device '.*' not found/.test(String(e.stderr ?? e.message))) throw e;
        console.log(`driver: the phone left adb; waiting for it (${String(e.stderr ?? "").trim()})`);
        execFileSync(bin, ["wait-for-device"], { timeout: 120_000 });
      }
    }
  };
  if (!/^[A-Za-z0-9/._-]+$/.test(dir)) throw new Error(`folder: ${dir}`);
  return {
    read: (name) => again(`cat ${dir}/${name} 2>/dev/null || true`),
    write(name, s) {
      if (s.includes("'")) throw new Error("a quote in the answer");
      again(`echo '${s}' > ${dir}/${name}.part && mv ${dir}/${name}.part ${dir}/${name}`);
    },
    run: (a) => adb(adbScript(a)),
    geometry() {
      const out = again("wm size");
      const m = /Override size: (\d+)x(\d+)/.exec(out) ?? /Physical size: (\d+)x(\d+)/.exec(out);
      if (!m) throw new Error(`wm size: ${out}`);
      return { points: calibrationPoints(0, 0, +m[1], +m[2]), box: phoneBox(+m[1], +m[2]) };
    },
  };
}

const STEP_TIMEOUT_MS = 300_000;

async function main([platform, dir, win]) {
  const io = platform === "linux" ? linux(dir, win) : platform === "android" ? android(dir) : null;
  if (!io || !dir || (platform === "linux" && !win)) {
    throw new Error("usage: input-driver.mjs linux <folder> <window> | android <folder>");
  }
  const { points, box } = io.geometry();
  console.log(`driver: safe area ${JSON.stringify(box)}`);
  const run = (a) => {
    checkInside(a, box);
    io.run(a);
  };
  for (let k = 0; ; k++) {
    const name = `input-plan-${k}.json`;
    const t0 = Date.now();
    let text;
    while (!(text = io.read(name)).trim()) {
      if (Date.now() - t0 > STEP_TIMEOUT_MS) throw new Error(`no ${name} after ${STEP_TIMEOUT_MS} ms`);
      await new Promise((r) => setTimeout(r, 50));
    }
    const plan = JSON.parse(text);
    if (plan.end) {
      console.log(`driver: end after ${k} plans`);
      return;
    }
    let answer = {};
    if (plan.calibrate) {
      for (const p of points) run({ t: "click", ...p });
      answer = { sent: points };
    } else {
      for (const a of plan.actions) run(a);
    }
    if (k % 20 === 0) console.log(`driver: plan ${k} done (${plan.note ?? ""})`);
    io.write(`input-done-${k}.json`, JSON.stringify(answer));
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  main(process.argv.slice(2)).catch((e) => {
    console.error(`driver: ${e.message}`);
    process.exit(1);
  });
}

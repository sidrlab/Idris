// Criterion 3 (а), (б) by real input (#46): the input mode. The page records
// the ends of the selection on every selectionchange, keyup and pointerup and
// checks each against the Rust oracle by raw DOM offset (input.ts). The input
// comes from the host (input-driver.mjs): it performs the plans this mode
// writes (input_put) and answers each (input_get).
//   Calibration: two clicks or taps of the driver map client coordinates to
//     the driver's.
//   (а) gestures: on the desktop a mouse drag along every line of every
//     revision, left to right and back; on a touch screen a long press then a
//     drag along the line, both ways, and long presses along the line.
//   (б) keys: Shift+Left and Shift+Right over the whole revision from a
//     selection of its first grapheme and of its last; every stop must be a
//     boundary. Next to each run,
//     the same presses by Selection.modify("extend"), the path the self-test
//     takes for (б): equal or not is reported.
import { loadRevision } from "./criterion3.ts";
import {
  calibrate,
  checkEnds,
  dragPath,
  endOffset,
  focusStops,
  ligatures,
  type Calibration,
  type Ends,
  type PosNode,
  type Pt,
} from "./input.ts";
import { invoke, progress, type ModeInfo, type SuiteResult } from "./ipc.ts";

const STEP_TIMEOUT_MS = 300_000;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const frames = () => new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(r)));
/** After the driver's answer: the last selectionchange tasks run. */
const settle = async () => {
  await frames();
  await sleep(150);
};

interface Rec extends Ends {
  ev: string;
  /** clientX of the last pointer move before the record. */
  px: number | null;
}

class Recorder {
  recs: Rec[] = [];
  downs: Pt[] = [];
  px: number | null = null;
  constructor(host: HTMLElement) {
    const pos = (n: Node | null, o: number) => (n ? endOffset(n as unknown as PosNode, o, host as unknown as PosNode) : null);
    const rec = (ev: string) => () => {
      const s = window.getSelection();
      if (!s || s.rangeCount === 0) return;
      this.recs.push({ ev, anchor: pos(s.anchorNode, s.anchorOffset), focus: pos(s.focusNode, s.focusOffset), px: this.px });
    };
    document.addEventListener("selectionchange", rec("selectionchange"));
    document.addEventListener("keyup", rec("keyup"));
    document.addEventListener("pointerup", rec("pointerup"));
    document.addEventListener("pointerdown", (e) => {
      this.downs.push({ x: e.clientX, y: e.clientY });
      this.px = e.clientX;
    });
    document.addEventListener("pointermove", (e) => {
      this.px = e.clientX;
    });
  }
  take(): Rec[] {
    const r = this.recs;
    this.recs = [];
    return r;
  }
}

let planNo = 0;
async function step(plan: object): Promise<Record<string, unknown>> {
  const k = planNo++;
  await invoke("input_put", { name: `input-plan-${k}.json`, body: JSON.stringify(plan) });
  const t0 = performance.now();
  for (;;) {
    const s = await invoke<string | null>("input_get", { name: `input-done-${k}.json` });
    if (s) return JSON.parse(s) as Record<string, unknown>;
    if (performance.now() - t0 > STEP_TIMEOUT_MS) throw new Error(`no answer to plan ${k}`);
    await sleep(30);
  }
}

/** Lines of a block: vertical centre and horizontal extent, document coordinates. */
function lines(p: HTMLElement): { y: number; left: number; right: number }[] {
  const r = document.createRange();
  r.selectNodeContents(p.firstChild ?? p);
  const out: { y: number; left: number; right: number; h: number }[] = [];
  for (const rect of r.getClientRects()) {
    if (rect.height <= 0) continue;
    const y = (rect.top + rect.bottom) / 2 + window.scrollY;
    const l = out.find((v) => Math.abs(v.y - y) < v.h / 2);
    if (l) {
      l.left = Math.min(l.left, rect.left);
      l.right = Math.max(l.right, rect.right);
    } else out.push({ y, left: rect.left, right: rect.right, h: rect.height });
  }
  return out.sort((a, b) => a.y - b.y);
}

/** Scrolls a document y to 40% of the window; its client y after that,
 * which must lie in the middle half of the window: on the phone the app
 * draws edge to edge, and a touch near the top or the bottom would land on
 * the status or the navigation bar (the driver refuses such points too). */
async function show(y: number): Promise<number> {
  window.scrollTo(0, Math.max(0, y - 0.4 * window.innerHeight));
  await frames();
  const c = y - window.scrollY;
  if (c < 0.25 * window.innerHeight || c > 0.75 * window.innerHeight) {
    throw new Error(`line at client y ${c.toFixed(1)} outside the middle of the window`);
  }
  return c;
}

function clear(): void {
  window.getSelection()?.removeAllRanges();
}

export async function inputMode(host: HTMLElement, info: ModeInfo): Promise<void> {
  const touch = info.os === "android";
  const rec = new Recorder(host);
  const env = { ...info, userAgent: navigator.userAgent, devicePixelRatio, window: [innerWidth, innerHeight] };
  const gFail: string[] = [];
  const kFail: string[] = [];
  const notes: Record<string, unknown> = {};
  const ligs: object[] = [];
  let ends = 0;
  let unmapped = 0;
  let stops = 0;
  let moved = 0;
  let cal: Calibration;
  try {
    await document.fonts.load('22px "Amiri"');
    await document.fonts.ready;
    host.replaceChildren();
    // Room above and below the text, so that every line scrolls to the
    // middle of the window (show).
    host.style.paddingTop = "45vh";
    document.body.style.paddingBottom = "100vh";
    await frames();
    progress("input: calibration");
    rec.downs = [];
    const answer = await step({ calibrate: true, note: "calibration" });
    await settle();
    const sent = answer.sent as [Pt, Pt];
    if (rec.downs.length < 2) throw new Error(`calibration: the page saw ${rec.downs.length} of 2 clicks`);
    cal = calibrate(sent, [rec.downs[0]!, rec.downs[1]!]);
    notes.calibration = { sent, seen: rec.downs.slice(0, 2), map: cal };

    const n = await invoke<number>("revision_count");
    for (let i = 0; i < n; i++) {
      const { text, blocks, boundaries } = await loadRevision(host, i);
      await frames();
      const reachedG = new Set<number>();
      progress(`input: rev ${i} gestures`);
      // (а) gestures along every line.
      let line = 0;
      for (const p of blocks) {
        for (const l of lines(p)) {
          const gestures: [string, object][] = [];
          const y = await show(l.y);
          if (touch) {
            // A long press must start on the text.
            gestures.push(["long press, drag →", { t: "drag", path: dragPath(cal, y, l.left + 2, l.right + 4, 3), hold: 800, pause: 0 }]);
            gestures.push(["long press, drag ←", { t: "drag", path: dragPath(cal, y, l.right - 2, l.left - 4, 3), hold: 800, pause: 0 }]);
            for (let x = l.left + 3; x < l.right; x += 32) {
              gestures.push([`long press x=${x.toFixed(0)}`, { t: "drag", path: dragPath(cal, y, x, x, 1), hold: 800, pause: 0 }]);
            }
          } else {
            gestures.push(["drag →", { t: "drag", path: dragPath(cal, y, l.left - 4, l.right + 4, 1), hold: 600, pause: 4 }]);
            gestures.push(["drag ←", { t: "drag", path: dragPath(cal, y, l.right + 4, l.left - 4, 1), hold: 600, pause: 4 }]);
          }
          for (const [what, action] of gestures) {
            clear();
            await settle();
            rec.take();
            await step({ actions: [action], note: `rev ${i} line ${line} ${what}` });
            await settle();
            const rs = rec.take();
            const c = checkEnds(rs, boundaries);
            ends += c.ends;
            unmapped += c.unmapped;
            for (const b of c.reached) reachedG.add(b);
            for (const b of c.bad) {
              if (gFail.length < 50) {
                const r = rs[b.record]!;
                gFail.push(`(а) rev ${i} line ${line} ${what}: ${b.end} ${b.offset} is not a boundary (${r.ev}, pointer x≈${r.px?.toFixed(1)})`);
              }
            }
          }
          line++;
        }
      }
      clear();
      notes[`rev ${i} gestures reached`] = `${reachedG.size} of ${boundaries.size} boundaries`;

      // (б) Shift+arrows over the whole revision, from its start and its end.
      progress(`input: rev ${i} keys`);
      const sel = window.getSelection()!;
      const first = blocks[0]!.firstChild!;
      const last = blocks[blocks.length - 1]!.firstChild!;
      const total = text.length;
      const reachedK = new Set<number>();
      // Each run starts from a selection of the first or the last grapheme:
      // WebKitGTK 2.54.4 moves a collapsed selection in text that is not
      // editable by no arrow key (no caret browsing), it extends a range.
      const want = [...boundaries].sort((a, b) => a - b);
      const lastStart = Number(blocks[blocks.length - 1]!.dataset.start16);
      const runs = [
        ["start", first, 0, want[1]!],
        ["end", last, last.textContent!.length, want[want.length - 2]! - lastStart],
      ] as const;
      for (const [from, node, off, to] of runs) {
        for (const key of ["Left", "Right"] as const) {
          const presses = total + 4;
          const at = endOffset(node as unknown as PosNode, to, host as unknown as PosNode);
          // Selection.modify("extend") on the same presses from the same
          // selection, for comparison; ends outside the revision counted.
          sel.setBaseAndExtent(node, off, node, to);
          const viaModify: Ends[] = [{ anchor: at, focus: at }];
          for (let k = 0; k < presses; k++) {
            sel.modify("extend", key.toLowerCase(), "character");
            viaModify.push({ anchor: null, focus: endOffset(sel.focusNode as unknown as PosNode, sel.focusOffset, host as unknown as PosNode) });
          }
          const modifyOutside = viaModify.filter((r) => r.focus === null).length;
          sel.setBaseAndExtent(node, off, node, to);
          await settle();
          rec.take();
          await step({ actions: [{ t: "keys", key, n: presses, pause: 15 }], note: `rev ${i} keys ${from} ${key}` });
          await settle();
          const rs = rec.take();
          const c = checkEnds(rs, boundaries);
          const seen = focusStops([{ anchor: at, focus: at }, ...rs]);
          stops += seen.length;
          if (seen.length > 1) moved++;
          for (const s of seen) reachedK.add(s);
          for (const b of c.bad) {
            if (kFail.length < 50) kFail.push(`(б) rev ${i} from ${from} Shift+${key}: ${b.end} ${b.offset} is not a boundary`);
          }
          const modifyStops = focusStops(viaModify);
          const same = JSON.stringify(seen) === JSON.stringify(modifyStops) && modifyOutside === 0;
          notes[`rev ${i} Shift+${key} from ${from}`] = {
            keys: seen,
            sameAsSelectionModify: same,
            ...(same ? {} : { selectionModify: modifyStops, selectionModifyOutside: modifyOutside }),
          };
        }
      }
      const missed = [...boundaries].filter((b) => !reachedK.has(b)).sort((a, b) => a - b);
      notes[`rev ${i} keys reached`] =
        `${boundaries.size - missed.length} of ${boundaries.size} boundaries` +
        (missed.length ? `, missed ${JSON.stringify(missed)}` : "");
      for (const g of ligatures(text, boundaries)) {
        ligs.push({
          rev: i,
          ...g,
          text: text.slice(g.start, g.end),
          byGesture: g.inner.filter((b) => reachedG.has(b)),
          byKeys: g.inner.filter((b) => reachedK.has(b)),
        });
      }
      sel.removeAllRanges();
    }
  } catch (e) {
    gFail.push(`threw: ${String(e)}`);
  }
  const gestures: SuiteResult = { ok: gFail.length === 0 && ends > 0, cases: ends, failures: gFail, notes: { unmapped } };
  if (moved === 0) kFail.push("no key run moved the selection");
  const keys: SuiteResult = { ok: kFail.length === 0, cases: stops, failures: kFail, notes: { runsThatMoved: moved } };
  const report = { ok: gestures.ok && keys.ok, env, suites: { gestures, keys }, ligatures: ligs, notes };
  progress(`input: gestures ${gestures.ok ? "ok" : "FAIL"} (${ends} ends), keys ${keys.ok ? "ok" : "FAIL"} (${stops} stops)`);
  // The driver ends on this plan and does not answer it.
  await invoke("input_put", { name: `input-plan-${planNo++}.json`, body: JSON.stringify({ end: true }) });
  await invoke("report", new TextEncoder().encode(JSON.stringify(report)));
}

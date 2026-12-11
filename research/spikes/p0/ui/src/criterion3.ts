// Criterion 3 (а), (б) on the engine at hand. (а), as reworded by the owner
// (DECISION §33): every caret position the interface takes for a point on a
// line (caret.ts: the engine's offset, corrected to an end of the cluster it
// falls in), over every horizontal position of every line, is a grapheme
// boundary of the Rust oracle; the engine's raw offsets inside a cluster are
// counted and reported for information.
// (б): moving by character through the engine's own caret movement
// (Selection.modify, the path of the arrow keys in WebKit and Blink) visits
// exactly the Rust boundaries.
import { caretFromPoint } from "./caret.ts";
import { decodeEntry } from "./codec.ts";
import { invoke, progress, type SuiteResult } from "./ipc.ts";
import { renderRevision, revisionOffset } from "./text.ts";

/** Vertical centres of the line boxes of a block's text. */
function lineCentres(p: HTMLElement): number[] {
  const r = document.createRange();
  r.selectNodeContents(p.firstChild ?? p);
  const ys: number[] = [];
  for (const rect of r.getClientRects()) {
    const y = (rect.top + rect.bottom) / 2;
    if (rect.height > 0 && !ys.some((v) => Math.abs(v - y) < rect.height / 2)) ys.push(y);
  }
  return ys.sort((a, b) => a - b);
}

function text16(blocks: HTMLElement[]): number {
  const last = blocks[blocks.length - 1]!;
  return Number(last.dataset.start16) + (last.firstChild?.textContent?.length ?? 0);
}

export async function loadRevision(host: HTMLElement, i: number) {
  const entry = decodeEntry(new Uint8Array(await invoke<ArrayBuffer>("revision", { i })));
  const blocks = renderRevision(host, entry.txt);
  const boundaries = new Set(await invoke<number[]>("boundaries16", { i }));
  return { text: entry.txt, blocks, boundaries };
}

export async function criterion3(host: HTMLElement): Promise<SuiteResult> {
  await document.fonts.load('16px "Amiri"');
  await document.fonts.ready;
  const n = await invoke<number>("revision_count");
  const failures: string[] = [];
  const step = 1 / (window.devicePixelRatio || 1);
  let probes = 0;
  let lines = 0;
  const visual: Record<string, unknown> = {};
  const raw: string[] = [];
  let rawInside = 0;
  for (let i = 0; i < n; i++) {
    const { blocks, boundaries } = await loadRevision(host, i);
    progress(`c3 rev ${i}: ${blocks.length} blocks, (а)`);
    const sorted = [...boundaries].sort((a, b) => a - b);
    const hit = new Set<number>();
    let inside = 0;
    // (а) caret from every horizontal position of every line.
    for (const p of blocks) {
      const box = p.getBoundingClientRect();
      for (const y of lineCentres(p)) {
        lines++;
        for (let x = box.left - 4; x <= box.right + 4; x += step) {
          const c = caretFromPoint(x, y, sorted);
          if (!c || !p.contains(c.block)) continue;
          probes++;
          hit.add(c.off);
          const at = `rev ${i} x=${x.toFixed(2)} y=${y.toFixed(1)}`;
          if (!boundaries.has(c.raw)) {
            inside++;
            if (raw.length < 50) raw.push(`${at}: engine offset ${c.raw} inside a cluster → ${c.off} (${c.geometry})`);
          }
          if (!boundaries.has(c.off) && failures.length < 50) {
            failures.push(`(а) ${at}: offset ${c.off} is not a boundary`);
          }
        }
      }
    }
    rawInside += inside;
    if (inside > 0) visual[`rev ${i} (а) engine offsets inside a cluster`] = inside;
    progress(`c3 rev ${i}: (а) done, ${probes} probes so far; (б)`);
    // (б) logical movement by character over the whole revision: it crosses
    // from block to block (the separator is a boundary on both sides).
    const sel = window.getSelection()!;
    const first = blocks[0]!.firstChild!;
    const last = blocks[blocks.length - 1]!.firstChild!;
    const total = text16(blocks);
    const want = [...boundaries].sort((a, b) => a - b);
    const ends = { forward: [first, 0], backward: [last, last.textContent!.length] } as const;
    for (const dir of ["forward", "backward"] as const) {
      sel.collapse(ends[dir][0], ends[dir][1]);
      const seen = [revisionOffset(sel.focusNode!, sel.focusOffset)!];
      for (let k = 0; k < total + 4; k++) {
        sel.modify("move", dir, "character");
        const off = revisionOffset(sel.focusNode!, sel.focusOffset);
        if (off === null || off === seen[seen.length - 1]) break;
        seen.push(off);
      }
      const got = [...seen].sort((a, b) => a - b);
      if (JSON.stringify(got) !== JSON.stringify(want)) {
        failures.push(`(б) rev ${i} ${dir}: visited ${JSON.stringify(seen)}, boundaries ${JSON.stringify(want)}`);
      }
    }
    // Visual movement (left/right) from both ends of each block: every stop
    // must be a boundary; how many boundaries it reaches is reported.
    for (const p of blocks) {
      const t = p.firstChild;
      if (!t) continue;
      const len = t.textContent!.length;
      const stops = new Set<number>();
      for (const from of [0, len]) {
        for (const dir of ["right", "left"] as const) {
          sel.collapse(t, from);
          for (let k = 0; k < 2 * len + 4; k++) {
            sel.modify("move", dir, "character");
            const off = revisionOffset(sel.focusNode!, sel.focusOffset);
            if (off === null || !p.contains(sel.focusNode)) break;
            if (!boundaries.has(off)) failures.push(`(б) rev ${i} ${dir}: stop ${off} is not a boundary`);
            stops.add(off);
          }
        }
      }
      const inBlock = want.filter((b) => b >= Number(p.dataset.start16) && b <= Number(p.dataset.start16) + len);
      visual[`rev ${i} block ${p.dataset.start16} left/right reached`] = `${stops.size} of ${inBlock.length}`;
    }
    const all = [...boundaries].length;
    visual[`rev ${i} (а) reached`] = `${[...hit].filter((h) => boundaries.has(h)).length} of ${all} boundaries`;
  }
  const notes = {
    lines,
    step,
    "(а) engine offsets inside a cluster": rawInside,
    ...visual,
    "(а) engine offsets inside a cluster, first 50": raw,
  };
  return { ok: failures.length === 0 && probes > 0, cases: probes, failures, notes };
}

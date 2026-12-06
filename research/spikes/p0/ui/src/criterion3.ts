// Criterion 3 (а), (б) on the engine at hand. (а): every caret position the
// engine returns for a point on a line, over every horizontal position of every
// line, is a grapheme boundary of the Rust oracle, by raw DOM offset.
// (б): moving by character through the engine's own caret movement
// (Selection.modify, the path of the arrow keys in WebKit and Blink) visits
// exactly the Rust boundaries.
import { decodeEntry } from "./codec.ts";
import { invoke, progress, type SuiteResult } from "./ipc.ts";
import { renderRevision, revisionOffset } from "./text.ts";

type Caret = { node: Node; offset: number } | null;

function caretAt(x: number, y: number): Caret {
  const d = document as Document & {
    caretPositionFromPoint?: (x: number, y: number) => { offsetNode: Node; offset: number } | null;
    caretRangeFromPoint?: (x: number, y: number) => Range | null;
  };
  if (d.caretPositionFromPoint) {
    const c = d.caretPositionFromPoint(x, y);
    return c ? { node: c.offsetNode, offset: c.offset } : null;
  }
  const r = d.caretRangeFromPoint?.(x, y);
  return r ? { node: r.startContainer, offset: r.startOffset } : null;
}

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
  for (let i = 0; i < n; i++) {
    const { blocks, boundaries } = await loadRevision(host, i);
    progress(`c3 rev ${i}: ${blocks.length} blocks, (а)`);
    const hit = new Set<number>();
    // (а) caret from every horizontal position of every line.
    for (const p of blocks) {
      const box = p.getBoundingClientRect();
      for (const y of lineCentres(p)) {
        lines++;
        for (let x = box.left - 4; x <= box.right + 4; x += step) {
          const c = caretAt(x, y);
          if (!c || !p.contains(c.node)) continue;
          const off = revisionOffset(c.node, c.offset);
          if (off === null) continue;
          probes++;
          hit.add(off);
          if (!boundaries.has(off) && failures.length < 50) {
            failures.push(`(а) rev ${i} x=${x.toFixed(2)} y=${y.toFixed(1)}: offset ${off} is not a boundary`);
          }
        }
      }
    }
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
  return { ok: failures.length === 0 && probes > 0, cases: probes, failures, notes: { lines, step, ...visual } };
}

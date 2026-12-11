// The caret at a point: the one place where the interface asks the engine for
// a caret position by coordinates. Blink (Android WebView 158) gives offsets
// inside a grapheme cluster there (U+0600 before a digit, a letter before
// ZWNJ); WebKitGTK does not. The interface corrects them: an offset inside a
// cluster goes to the end of that cluster nearest to the point horizontally,
// by the boundaries of the Rust oracle (criterion 3 (а), DECISION §33).
import { revisionOffset } from "./text.ts";

/**
 * The corrected caret offset. `sorted`: the boundaries, ascending, with `off`
 * between the first and the last; `xOf(b)`: the horizontal position of the
 * caret at boundary b on the line of the point, or null if there is none.
 * A boundary is kept. Inside a cluster: the end nearer to `x`; on a tie, or
 * with no position for either end, the start; an end without a position gives
 * way to the other.
 */
export function snapCaret(
  off: number,
  sorted: readonly number[],
  xOf: (b: number) => number | null,
  x: number,
): number {
  if (sorted.length === 0 || off < sorted[0]! || off > sorted[sorted.length - 1]!) {
    throw new RangeError(`offset ${off} outside the boundaries`);
  }
  let i = 0;
  while (sorted[i]! < off) i++;
  if (sorted[i] === off) return off;
  const lo = sorted[i - 1]!;
  const hi = sorted[i]!;
  const xl = xOf(lo);
  const xh = xOf(hi);
  if (xh === null) return lo;
  if (xl === null) return hi;
  return Math.abs(xh - x) < Math.abs(xl - x) ? hi : lo;
}

export interface Hit {
  /** The engine's offset in the revision text (UTF-16). */
  raw: number;
  /** The corrected offset: a boundary. */
  off: number;
  /** The block (paragraph element) the caret is in. */
  block: HTMLElement;
  /** When raw is inside a cluster, for the report: the caret positions of its ends and its boxes on the line. */
  geometry?: string;
}

/** The engine's caret at (x, y): a DOM position, or null. */
function engineCaret(x: number, y: number): { node: Node; offset: number } | null {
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

/** Horizontal position of the caret at revision offset `off16` in `p`, on the line through y. */
function caretX(p: HTMLElement, off16: number, y: number): number | null {
  const t = p.firstChild;
  if (!t) return null;
  const o = off16 - Number(p.dataset.start16);
  if (o < 0 || o > t.textContent!.length) return null;
  const r = document.createRange();
  r.setStart(t, o);
  r.collapse(true);
  for (const q of r.getClientRects()) if (y >= q.top && y <= q.bottom) return q.left;
  return null;
}

/**
 * The caret at (x, y) in a revision shown by renderRevision, with its offset
 * corrected; null outside the revision's blocks. `sorted`: the revision's
 * boundaries (UTF-16), ascending.
 */
export function caretFromPoint(x: number, y: number, sorted: readonly number[]): Hit | null {
  const c = engineCaret(x, y);
  if (!c) return null;
  const raw = revisionOffset(c.node, c.offset);
  if (raw === null) return null;
  const block = (c.node.nodeType === Node.TEXT_NODE ? c.node.parentElement : c.node) as HTMLElement;
  const off = snapCaret(raw, sorted, (b) => caretX(block, b, y), x);
  if (sorted.includes(raw)) return { raw, off, block };
  const hi = sorted.find((b) => b > raw)!;
  const lo = sorted[sorted.indexOf(hi) - 1]!;
  const at = (b: number) => caretX(block, b, y)?.toFixed(2) ?? "none";
  return { raw, off, block, geometry: `${lo} at ${at(lo)}, ${hi} at ${at(hi)}, cluster ${clusterBoxes(block, lo, hi, y)}` };
}

/** The boxes of the text between revision offsets lo and hi in `p` on the line through y, as "[left, right]". */
function clusterBoxes(p: HTMLElement, lo: number, hi: number, y: number): string {
  const t = p.firstChild!;
  const base = Number(p.dataset.start16);
  const r = document.createRange();
  r.setStart(t, lo - base);
  r.setEnd(t, hi - base);
  const boxes = [...r.getClientRects()].filter((q) => y >= q.top && y <= q.bottom);
  return boxes.map((q) => `[${q.left.toFixed(2)}, ${q.right.toFixed(2)}]`).join(" ") || "none";
}

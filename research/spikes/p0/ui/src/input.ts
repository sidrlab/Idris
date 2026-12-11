// Criterion 3 by real input (#46): the checks of the input mode, free of the
// DOM so the interface tests run them in Node. The mode itself is in
// inputmode.ts; the host side that moves the pointer and presses keys is
// input-driver.mjs.

export interface Pt {
  x: number;
  y: number;
}

/** driver = s·client + d on each axis. */
export interface Calibration {
  sx: number;
  dx: number;
  sy: number;
  dy: number;
}

/** The map from client to driver coordinates, from two clicks the driver
 * made at `sent` and the page saw at `seen`. */
export function calibrate(sent: [Pt, Pt], seen: [Pt, Pt]): Calibration {
  const axis = (a: number, b: number, c: number, d: number): [number, number] => {
    if (Math.abs(d - c) < 1) throw new Error(`calibration: clicks ${c} and ${d} too close`);
    const s = (b - a) / (d - c);
    return [s, a - s * c];
  };
  const [sx, dx] = axis(sent[0].x, sent[1].x, seen[0].x, seen[1].x);
  const [sy, dy] = axis(sent[0].y, sent[1].y, seen[0].y, seen[1].y);
  return { sx, dx, sy, dy };
}

/** A client point in driver coordinates, whole pixels. */
export function toDriver(c: Calibration, p: Pt): Pt {
  return { x: Math.round(c.sx * p.x + c.dx), y: Math.round(c.sy * p.y + c.dy) };
}

/** The part of a DOM node endOffset reads (a Node in the page). */
export interface PosNode {
  nodeType: number;
  parentNode: PosNode | null;
  textContent: string | null;
  dataset?: { start16?: string };
  childNodes?: ArrayLike<PosNode>;
}

const TEXT_NODE = 3;

function blockStart(n: PosNode): number | null {
  const s = n.dataset?.start16;
  return n.nodeType !== TEXT_NODE && s !== undefined ? Number(s) : null;
}

/** UTF-16 offset in the revision text of a selection end (node, offset) in
 * the revision shown in host (text.ts: one block per paragraph, its single
 * text node), by the raw DOM offset; null outside the revision. A position
 * between blocks is the start of the next block, or the end of the text. */
export function endOffset(node: PosNode, offset: number, host: PosNode): number | null {
  const blockEnd = (p: PosNode) => blockStart(p)! + (p.textContent?.length ?? 0);
  if (node === host) {
    const kids = host.childNodes ?? [];
    if (offset < kids.length) return blockStart(kids[offset]!);
    return kids.length > 0 ? blockEnd(kids[kids.length - 1]!) : null;
  }
  if (node.nodeType === TEXT_NODE) {
    const p = node.parentNode;
    if (!p || p.parentNode !== host || blockStart(p) === null) return null;
    return blockStart(p)! + offset;
  }
  if (node.parentNode !== host || blockStart(node) === null) return null;
  return offset === 0 ? blockStart(node) : blockEnd(node);
}

export interface Ligature {
  name: "lam-alef" | "Allah";
  /** UTF-16 range of the letters and their marks. */
  start: number;
  end: number;
  /** Boundaries of the oracle strictly inside the range. */
  inner: number[];
}

// Arabic marks U+064B–U+0652 between the letters; the ligatures of Amiri
// these texts contain (README, for information: reachability by gesture).
const LIGATURES: [Ligature["name"], RegExp][] = [
  ["lam-alef", /ل[ً-ْ]*[آأإا][ً-ْ]*/g],
  ["Allah", /الل[ً-ْ]*ه[ً-ْ]*/g],
];

/** The lam-alef and Allah ligatures of a text, in text order, with the
 * boundaries inside each. */
export function ligatures(text: string, boundaries: ReadonlySet<number>): Ligature[] {
  const out: Ligature[] = [];
  for (const [name, re] of LIGATURES) {
    for (const m of text.matchAll(re)) {
      const start = m.index;
      const end = start + m[0].length;
      const inner = [...boundaries].filter((b) => b > start && b < end).sort((a, b) => a - b);
      out.push({ name, start, end, inner });
    }
  }
  return out.sort((a, b) => a.start - b.start);
}

/** The ends of the selection at one moment (endOffset; null outside). */
export interface Ends {
  anchor: number | null;
  focus: number | null;
}

export interface EndCheck {
  /** Ends inside the revision. */
  ends: number;
  /** Ends outside it (endOffset null). */
  unmapped: number;
  /** Boundaries some end reached, ascending. */
  reached: number[];
  /** Ends that are not boundaries: index of the record, which end, offset. */
  bad: { record: number; end: "anchor" | "focus"; offset: number }[];
}

/** Criterion 3: every end of a selection the input made is a boundary. */
export function checkEnds(records: readonly Ends[], boundaries: ReadonlySet<number>): EndCheck {
  const r: EndCheck = { ends: 0, unmapped: 0, reached: [], bad: [] };
  const reached = new Set<number>();
  records.forEach((rec, i) => {
    for (const end of ["anchor", "focus"] as const) {
      const off = rec[end];
      if (off === null) {
        r.unmapped++;
        continue;
      }
      r.ends++;
      if (boundaries.has(off)) reached.add(off);
      else r.bad.push({ record: i, end, offset: off });
    }
  });
  r.reached = [...reached].sort((a, b) => a - b);
  return r;
}

/** The positions a key run moved the focus through: focus offsets inside
 * the revision, repeats in a row dropped. */
export function focusStops(records: readonly Ends[]): number[] {
  const out: number[] = [];
  for (const { focus } of records) {
    if (focus !== null && focus !== out[out.length - 1]) out.push(focus);
  }
  return out;
}

/** Driver points of a drag along client y from client x `from` to `to`
 * (both ends included) in client steps of `step`; a point that rounds to the
 * driver pixel before it is dropped. */
export function dragPath(c: Calibration, y: number, from: number, to: number, step: number): Pt[] {
  const n = Math.round(Math.abs(to - from) / step);
  const dir = to >= from ? 1 : -1;
  const out: Pt[] = [];
  for (let k = 0; k <= n; k++) {
    const p = toDriver(c, { x: from + dir * k * step, y });
    const last = out[out.length - 1];
    if (!last || last.x !== p.x || last.y !== p.y) out.push(p);
  }
  return out;
}

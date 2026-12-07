// Criterion 2: the stage breakdown of one measured page show and the summary
// of repeated runs. Pure functions; bench.ts measures.

/** One measured page show: an open run (open, then page 1) or a goto or
 * zoom run (render only). JS times in ms, Rust times in µs. */
export interface Measured {
  /** From the call to the frame with the page (JS clock). */
  totalMs: number;
  /** Round trip of `pdf_open` and its Rust part (open runs only). */
  openRtMs?: number;
  parseUs?: number;
  /** Round trip of `pdf_render` and its Rust parts (the frame header). */
  renderRtMs: number;
  pageUs: number;
  renderUs: number;
  copyUs: number;
  /** ImageData and putImageData. */
  canvasMs: number;
  /** From putImageData to the second requestAnimationFrame. */
  frameMs: number;
}

/** In ms. parse: document and page; render: rasterization with the image
 * decoding (its share is measured apart: decodeShare); copy: bitmap into
 * the response; ipc: the round trips less the Rust work; other: the rest. */
export interface Stages {
  parse: number;
  render: number;
  copy: number;
  ipc: number;
  canvas: number;
  frame: number;
  other: number;
}

export function stages(m: Measured): Stages {
  const openRust = (m.parseUs ?? 0) / 1000;
  const renderRust = (m.pageUs + m.renderUs + m.copyUs) / 1000;
  const s = {
    parse: openRust + m.pageUs / 1000,
    render: m.renderUs / 1000,
    copy: m.copyUs / 1000,
    ipc: (m.openRtMs ?? 0) - openRust + (m.renderRtMs - renderRust),
    canvas: m.canvasMs,
    frame: m.frameMs,
  };
  const known = s.parse + s.render + s.copy + s.ipc + s.canvas + s.frame;
  return { ...s, other: m.totalMs - known };
}

/** One page of a decode run (`pdf_decode`): rendered twice at the bench
 * width with the same page object, in a document of its own. */
export interface DecodeRun {
  images: number;
  coldUs: number;
  warmUs: number;
}

/** The image decoding inside a render, in ms: PDFium caches the decoded image
 * in the page object, so the second render does not decode. It decodes as the
 * render needs (JPEG 2000 at a reduced resolution), not at full resolution.
 * A page without images has none (its second render is faster too: glyphs). */
export function decodeShare(r: DecodeRun): number {
  return r.images > 0 ? (r.coldUs - r.warmUs) / 1000 : 0;
}

export interface Summary {
  n: number;
  min: number | null;
  median: number | null;
  max: number | null;
  /** How many values are strictly less than the limit. */
  under: number;
}

function median(sorted: number[]): number | null {
  const n = sorted.length;
  if (n === 0) return null;
  const h = Math.floor(n / 2);
  return n % 2 ? sorted[h]! : (sorted[h - 1]! + sorted[h]!) / 2;
}

export function summarize(xs: number[], limitMs = 1000): Summary {
  const s = [...xs].sort((a, b) => a - b);
  return {
    n: s.length,
    min: s[0] ?? null,
    median: median(s),
    max: s[s.length - 1] ?? null,
    under: s.filter((x) => x < limitMs).length,
  };
}

export function stageMedians(runs: Stages[]): Stages {
  const keys = ["parse", "render", "copy", "ipc", "canvas", "frame", "other"] as const;
  const out = {} as Stages;
  for (const k of keys) out[k] = median(runs.map((r) => r[k]).sort((a, b) => a - b)) ?? 0;
  return out;
}

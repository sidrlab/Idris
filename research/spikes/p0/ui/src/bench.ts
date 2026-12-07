// Criterion 2 bench (README, criterion 2). PDFium is bound first, outside the
// times. For each file, RUNS runs of: open the document and show page 1 at the
// window width; goto a far page; zoom that page to 1×, 1.5×, 2×, 3× the width.
// Each time is from the call to the second requestAnimationFrame after
// putImageData: the rendering update with the page has run and the frame is
// produced; when the compositor presents it on screen the page cannot observe,
// so that last step is not in the time. Image decoding is measured apart
// (pdf_decode, decodeShare), because PDFium's cache would skew the render
// times. Then, for information, the text layer of the text PDF.
import {
  decodeShare,
  stageMedians,
  stages,
  summarize,
  type DecodeRun,
  type Measured,
  type Stages,
} from "./benchstats.ts";
import { decodeFrame } from "./frame.ts";
import { invoke, progress } from "./ipc.ts";

const RUNS = 10;
/** Page number of goto; the last page if the document is shorter. */
const GOTO_PAGE = 450;
const SCALES = [1, 1.5, 2, 3] as const;
const LIMIT_MS = 1000;

interface OpenInfo {
  pages: number;
  width_pt: number;
  height_pt: number;
  parse_us: number;
}
interface BenchData {
  files: [string, string][];
  source: string;
}
/** The PDFium file bound (pdf_init): run.sh checks its sum and mapping. */
interface LibraryInfo {
  path: string;
  sha256: string;
  mappedBefore: string[] | null;
  mapped: string[] | null;
}

type Shown = Omit<Measured, "totalMs" | "openRtMs" | "parseUs"> & {
  end: number;
  width: number;
  height: number;
};
interface Run extends Measured {
  stages: Stages;
  width: number;
  height: number;
}

const now = (): number => performance.now();
const twoFrames = (): Promise<void> =>
  new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(() => r())));

/** A page on a canvas in a full-window scroller, scaled to its width. */
class View {
  readonly viewer = document.createElement("div");
  readonly canvas = document.createElement("canvas");
  readonly ctx: CanvasRenderingContext2D;

  constructor(host: HTMLElement) {
    this.viewer.id = "viewer";
    this.viewer.append(this.canvas);
    host.append(this.viewer);
    this.ctx = this.canvas.getContext("2d")!;
  }

  clear(): void {
    this.canvas.width = 0;
    this.canvas.height = 0;
    this.viewer.scrollTo(0, 0);
  }

  /** Device pixels of a page `scale` × the viewer width. */
  widthPx(scale: number): number {
    return Math.round(this.viewer.clientWidth * scale * devicePixelRatio);
  }

  async show(page: number, scale: number): Promise<Shown> {
    this.viewer.scrollTo(0, 0);
    const width = this.widthPx(scale);
    const a = now();
    const buf = await invoke<ArrayBuffer>("pdf_render", { page, width });
    const b = now();
    const f = decodeFrame(buf);
    this.canvas.width = f.width;
    this.canvas.height = f.height;
    this.canvas.style.width = `${f.width / devicePixelRatio}px`;
    this.canvas.style.height = `${f.height / devicePixelRatio}px`;
    this.ctx.putImageData(new ImageData(f.pixels, f.width, f.height), 0, 0);
    const c = now();
    await twoFrames();
    const end = now();
    return {
      renderRtMs: b - a,
      pageUs: f.pageUs,
      renderUs: f.renderUs,
      copyUs: f.copyUs,
      canvasMs: c - b,
      frameMs: end - c,
      end,
      width: f.width,
      height: f.height,
    };
  }

  /** Why the page on screen is not the one asked for, or null. Checked
   * after the timed part: the canvas spans scale × the viewer width with the
   * page's proportions, starts at the viewer's top left, and its visible
   * part has ink (dark pixels), read back from the canvas. */
  check(scale: number, info: OpenInfo): string | null {
    const v = this.viewer.getBoundingClientRect();
    const c = this.canvas.getBoundingClientRect();
    const wantCss = this.viewer.clientWidth * scale;
    if (Math.abs(c.width - wantCss) > 1) return `canvas ${c.width} css px wide, want ${wantCss}`;
    if (Math.abs(c.left - v.left) > 1 || Math.abs(c.top - v.top) > 1) return "canvas not at the top left";
    const wantH = (this.canvas.width * info.height_pt) / info.width_pt;
    if (Math.abs(this.canvas.height - wantH) > 1) return `height ${this.canvas.height} px, want ${wantH}`;
    const w = Math.min(this.canvas.width, Math.round(this.viewer.clientWidth * devicePixelRatio));
    const h = Math.min(this.canvas.height, Math.round(this.viewer.clientHeight * devicePixelRatio));
    const px = this.ctx.getImageData(0, 0, w, h).data;
    let ink = 0;
    for (let i = 0; i < px.length; i += 4) {
      if (px[i]! * 299 + px[i + 1]! * 587 + px[i + 2]! * 114 < 128_000) ink++;
    }
    const share = ink / (w * h);
    return share > 0.001 ? null : `visible part has ink share ${share}`;
  }
}

function part(runs: Run[]) {
  return {
    totalMs: summarize(
      runs.map((r) => r.totalMs),
      LIMIT_MS,
    ),
    stagesMedianMs: stageMedians(runs.map((r) => r.stages)),
    runs,
  };
}

export async function bench(host: HTMLElement) {
  const data = await invoke<BenchData>("bench_data");
  const pdfium = await invoke<LibraryInfo>("pdf_init");
  const view = new View(host);
  const failures: string[] = [];
  const files = [];
  for (const [name, path] of data.files) {
    const open: Run[] = [];
    const goto: Run[] = [];
    const zoom = new Map<number, Run[]>(SCALES.map((k) => [k, []]));
    let info: OpenInfo | undefined;
    let gotoIdx = 0;
    const record = (into: Run[], m: Measured, s: Shown, what: string, scale: number): void => {
      const { end: _, ...times } = m as Measured & { end?: number };
      into.push({ ...times, stages: stages(m), width: s.width, height: s.height });
      const why = view.check(scale, info!);
      if (why) failures.push(`${name} ${what}: ${why}`);
    };
    for (let r = 0; r < RUNS; r++) {
      await invoke("pdf_close");
      view.clear();
      await twoFrames(); // a blank window before the open
      const t0 = now();
      info = await invoke<OpenInfo>("pdf_open", { path });
      const openRtMs = now() - t0;
      const s = await view.show(0, 1);
      const m = { totalMs: s.end - t0, openRtMs, parseUs: info.parse_us, ...s };
      record(open, m, s, `run ${r} open`, 1);

      gotoIdx = Math.min(GOTO_PAGE, info.pages) - 1;
      const t1 = now();
      const g = await view.show(gotoIdx, 1);
      record(goto, { totalMs: g.end - t1, ...g }, g, `run ${r} goto`, 1);

      for (const k of SCALES) {
        const t = now();
        const z = await view.show(gotoIdx, k);
        record(zoom.get(k)!, { totalMs: z.end - t, ...z }, z, `run ${r} zoom ${k}`, k);
      }
      progress(
        `bench ${name} run ${r}: open ${m.totalMs.toFixed(0)} ms, goto ${goto[r]!.totalMs.toFixed(0)} ms`,
      );
    }
    await invoke("pdf_close");
    view.clear();

    // Decode runs: page 1, then the goto page, at the width of the runs.
    const width = view.widthPx(1);
    const first: number[] = [];
    const far: number[] = [];
    let images = 0;
    for (let r = 0; r < RUNS; r++) {
      const [d1, d2] = await invoke<DecodeRun[]>("pdf_decode", { path, pages: [0, gotoIdx], width });
      first.push(decodeShare(d1!));
      far.push(decodeShare(d2!));
      images = d1!.images;
    }
    if (name.startsWith("scan-") && images === 0) failures.push(`${name}: no image decoded`);
    files.push({
      name,
      path,
      pages: info!.pages,
      pageSizePt: [info!.width_pt, info!.height_pt],
      gotoPage: gotoIdx + 1,
      open: part(open),
      goto: part(goto),
      zoom: Object.fromEntries([...zoom].map(([k, runs]) => [String(k), part(runs)])),
      decode: {
        imagesPerPage: images,
        widthPx: width,
        firstMs: summarize(first, LIMIT_MS),
        gotoMs: summarize(far, LIMIT_MS),
      },
    });
  }
  progress("bench text layer");
  const text = data.files.find(([n]) => n === "text.pdf")!;
  const textLayer = await invoke("pdf_text_layer", { pdf: text[1], source: data.source });
  return {
    ok: failures.length === 0,
    failures: failures.slice(0, 20),
    failureCount: failures.length,
    runs: RUNS,
    limitMs: LIMIT_MS,
    pdfium,
    files,
    textLayer,
  };
}

// Interactive mode (#48): what the owner checks by hand by the step list
// (MANUAL_CHECKS.md), in three tabs:
//   revisions: every TextRevision as paragraph blocks (text.ts), and the
//     Passage of the selection, by the same path as criterion 4;
//   Q-blocks: synthetic Quotes (core/src/qblocks.rs), each a block element
//     of its own: the block type first, then each UAX #9 paragraph of its
//     text as a block with its own direction (dir="auto"), then the
//     direction the engine gave next to the one expected by UAX #9 P2–P3;
//   PDF: a page of the synthetic PDFs of criterion 2 with page turns and
//     zoom; needs IDRIS_SPIKE_PDFIUM and IDRIS_SPIKE_DATA (run.sh interactive).
// The labels are Russian (lang="ru"): the owner reads them, and a screen
// reader announces the block type in that language.
import { decodeEntry, decodeQuote } from "./codec.ts";
import { decodeFrame } from "./frame.ts";
import { invoke, type ModeInfo } from "./ipc.ts";
import { pageFromInput, turnPage, zoomStep } from "./pager.ts";
import { paragraphs, renderRevision, revisionOffset } from "./text.ts";

type Kid = Node | string;
function h(tag: string, attrs: Record<string, string> = {}, ...kids: Kid[]): HTMLElement {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  e.append(...kids);
  return e;
}
/** An element of the interface itself: Russian, left to right. */
const ru = (tag: string, attrs: Record<string, string> = {}, ...kids: Kid[]) =>
  h(tag, { lang: "ru", dir: "ltr", ...attrs }, ...kids);

const hex = (s: string): string =>
  Array.from(s, (c) => "U+" + c.codePointAt(0)!.toString(16).toUpperCase().padStart(4, "0")).join(" ");

// ---- revisions ----

async function revisionsTab(sec: HTMLElement): Promise<void> {
  const status = ru("div", { class: "status", "aria-live": "polite" });
  const idle = () => status.replaceChildren("Выделите текст ревизии: здесь будет Passage выделения.");
  idle();
  sec.append(status);
  const n = await invoke<number>("revision_count");
  const texts: string[] = [];
  for (let i = 0; i < n; i++) {
    const entry = decodeEntry(new Uint8Array(await invoke<ArrayBuffer>("revision", { i })));
    texts.push(entry.txt);
    const box = h("div", { class: "revtext" });
    const blocks = renderRevision(box, entry.txt);
    sec.append(
      h("section", { class: "revision", "data-rev": String(i) }, ru("h2", {}, `Ревизия ${i}: ${blocks.length} абз.`), box),
    );
  }

  const revOf = (n: Node): number | null => {
    const e = n.nodeType === Node.TEXT_NODE ? n.parentElement : (n as Element);
    const s = e?.closest<HTMLElement>("section.revision");
    return s ? Number(s.dataset.rev) : null;
  };
  let seq = 0;
  document.addEventListener("selectionchange", () => {
    const k = ++seq;
    const sel = window.getSelection();
    if (!sel || sel.rangeCount === 0 || sel.isCollapsed) return idle();
    const r = sel.getRangeAt(0);
    const i = revOf(r.startContainer);
    if (i === null || i !== revOf(r.endContainer)) {
      return void status.replaceChildren("Выделение не внутри одной ревизии.");
    }
    const s16 = revisionOffset(r.startContainer, r.startOffset);
    const e16 = revisionOffset(r.endContainer, r.endOffset);
    if (s16 === null || e16 === null) {
      return void status.replaceChildren(`Ревизия ${i}: конец выделения вне текста ревизии.`);
    }
    void invoke<[number, number] | null>("passage", { i, start16: s16, end16: e16 }).then((p) => {
      if (k !== seq) return;
      if (!p) return void status.replaceChildren(`Ревизия ${i}: UTF-16 [${s16}, ${e16}) → пустой Passage.`);
      const txt = Array.from(texts[i]!).slice(p[0], p[0] + p[1]).join("");
      status.replaceChildren(
        ru("div", {}, `Ревизия ${i}: выделение UTF-16 [${s16}, ${e16}) → Passage: смещение ${p[0]}, длина ${p[1]} скаляров`),
        h("div", { class: "passage", dir: "auto" }, txt),
        ru("div", { class: "codes" }, p[1] <= 40 ? hex(txt) : `${hex(Array.from(txt).slice(0, 40).join(""))} …`),
      );
    });
  });
}

// ---- Q-blocks ----

interface QSample {
  what: string;
  expectDirs: string[];
  inlineSafe: boolean;
}

async function qblocksTab(sec: HTMLElement): Promise<void> {
  const samples = await invoke<QSample[]>("qblock_samples");
  const shown: [HTMLElement[], HTMLElement, QSample][] = [];
  for (let i = 0; i < samples.length; i++) {
    const q = decodeQuote(new Uint8Array(await invoke<ArrayBuffer>("qblock", { i })));
    const id = `qb-${q.pid}`;
    const paras = paragraphs(q.txt).map((p) => h("p", { dir: "auto" }, p.text));
    const info = ru("p", { class: "qb-info" });
    sec.append(
      h(
        "section",
        { class: "qb", "aria-labelledby": id },
        ru("h3", { id, class: "qb-type" }, `Найденный фрагмент, Q ${q.pid}`),
        h("div", { class: "qb-text" }, ...paras),
        info,
      ),
    );
    shown.push([paras, info, samples[i]!]);
  }
  // After layout: the direction each paragraph got.
  for (const [paras, info, s] of shown) {
    const got = paras.map((p) => getComputedStyle(p).direction);
    const same = JSON.stringify(got) === JSON.stringify(s.expectDirs);
    info.replaceChildren(
      `${s.what}. Направление абзацев: движок ${got.join(", ")}; по UAX #9 P2–P3 ${s.expectDirs.join(", ")}` +
        `${same ? "" : " — РАСХОЖДЕНИЕ"}. inline_safe: ${s.inlineSafe ? "да" : "нет"}.`,
    );
  }
}

// ---- PDF ----

interface OpenInfo {
  pages: number;
}
interface BenchData {
  files: [string, string][];
}

type Tab = HTMLElement & { onShow?: () => void };

async function pdfTab(sec: Tab, tabShown: () => boolean): Promise<void> {
  let data: BenchData;
  try {
    data = await invoke<BenchData>("bench_data");
  } catch (e) {
    sec.append(ru("p", { class: "status" }, `Страница PDF недоступна: ${String(e)}. PDF показывает запуск run.sh <linux|android> <rev> interactive.`));
    return;
  }
  const file = ru("select", { "aria-label": "Файл" }, ...data.files.map(([n], k) => h("option", { value: String(k) }, n))) as HTMLSelectElement;
  const prev = ru("button", {}, "◀ Пред.");
  const next = ru("button", {}, "След. ▶");
  const pageIn = ru("input", { size: "4", inputmode: "numeric", "aria-label": "Страница" }) as HTMLInputElement;
  const go = ru("button", {}, "Перейти");
  const of = ru("span");
  const out = ru("button", { "aria-label": "Уменьшить" }, "−");
  const zin = ru("button", { "aria-label": "Увеличить" }, "+");
  const zoomL = ru("span");
  const msg = ru("span", { class: "pdfmsg", "aria-live": "polite" });
  const canvas = h("canvas") as HTMLCanvasElement;
  const view = h("div", { class: "pdfview" }, canvas);
  sec.append(ru("div", { class: "pdfbar" }, file, prev, next, pageIn, of, go, out, zoomL, zin, msg), view);
  const ctx = canvas.getContext("2d")!;

  let pages = 0;
  let page = 0;
  let zoom = 1;
  let chain: Promise<void> = Promise.resolve();
  const queue = (f: () => Promise<void>): void => {
    chain = chain.then(f).catch((e) => void msg.replaceChildren(`ошибка: ${String(e)}`));
  };
  const fit = () => {
    view.style.height = `${Math.max(innerHeight - view.getBoundingClientRect().top, 100)}px`;
  };
  const render = async () => {
    fit();
    const width = Math.round(view.clientWidth * zoom * devicePixelRatio);
    const t0 = performance.now();
    const f = decodeFrame(await invoke<ArrayBuffer>("pdf_render", { page, width }));
    canvas.width = f.width;
    canvas.height = f.height;
    canvas.style.width = `${f.width / devicePixelRatio}px`;
    canvas.style.height = `${f.height / devicePixelRatio}px`;
    ctx.putImageData(new ImageData(f.pixels, f.width, f.height), 0, 0);
    view.scrollTo(0, 0);
    await new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(r)));
    pageIn.value = String(page + 1);
    of.replaceChildren(`из ${pages}`);
    zoomL.replaceChildren(`${Math.round(zoom * 100)}% ширины`);
    msg.replaceChildren(`${f.width}×${f.height} px, ${Math.round(performance.now() - t0)} мс`);
  };
  const open = async () => {
    const path = data.files[Number(file.value)]![1];
    msg.replaceChildren("открывается…");
    pages = (await invoke<OpenInfo>("pdf_open", { path })).pages;
    page = 0;
    await render();
  };
  file.addEventListener("change", () => queue(open));
  prev.addEventListener("click", () => queue(async () => ((page = turnPage(page, -1, pages)), await render())));
  next.addEventListener("click", () => queue(async () => ((page = turnPage(page, 1, pages)), await render())));
  const goto = () =>
    queue(async () => {
      const p = pageFromInput(pageIn.value, pages);
      if (p === null) return void msg.replaceChildren("номер страницы — целое число");
      page = p;
      await render();
    });
  go.addEventListener("click", goto);
  pageIn.addEventListener("keydown", (e) => (e as KeyboardEvent).key === "Enter" && goto());
  out.addEventListener("click", () => queue(async () => ((zoom = zoomStep(zoom, -1)), await render())));
  zin.addEventListener("click", () => queue(async () => ((zoom = zoomStep(zoom, 1)), await render())));
  addEventListener("resize", () => tabShown() && queue(render));
  // The first document opens when the tab is first shown: the view needs a size.
  let opened = false;
  sec.onShow = () => {
    if (!opened) queue(open);
    opened = true;
  };
}

// ---- tabs ----

export async function interactive(host: HTMLElement, info: ModeInfo): Promise<void> {
  document.getElementById("log")!.hidden = true;
  const tabs: [string, string][] = [
    ["revisions", "Ревизии"],
    ["qblocks", "Q-блоки"],
    ["pdf", "PDF"],
  ];
  const secs = new Map(tabs.map(([k]) => [k, h("div", { class: "tab", id: `tab-${k}` }) as Tab]));
  const buttons = tabs.map(([k, label]) => ru("button", { "data-tab": k }, label));
  const env = ru("span", { class: "env" }, `${info.os}, webview ${info.webview}, Unicode ${info.unicode}`);
  host.append(ru("nav", {}, ...buttons, env), ...secs.values());
  let current = "revisions";
  const show = (k: string) => {
    current = k;
    for (const [n, s] of secs) s.hidden = n !== k;
    for (const b of buttons) b.setAttribute("aria-pressed", String(b.dataset.tab === k));
    secs.get(k)!.onShow?.();
  };
  for (const b of buttons) b.addEventListener("click", () => show(b.dataset.tab!));
  show("revisions");
  await revisionsTab(secs.get("revisions")!);
  await qblocksTab(secs.get("qblocks")!);
  await pdfTab(secs.get("pdf")!, () => current === "pdf");
  show(current); // a tab chosen while the tabs were filled
}

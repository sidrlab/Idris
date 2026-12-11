// Criterion 4, seam 4b: a DOM selection is turned into UTF-16 offsets in the
// TextRevision text by the interface and into (offset, length) in scalars by
// Rust, ends inside a cluster widened outward. Expected values are worked out
// by hand from the revision texts (core/src/revisions.rs).
import { invoke, type SuiteResult } from "./ipc.ts";
import { loadRevision } from "./criterion3.ts";
import { revisionOffset } from "./text.ts";

interface Case {
  name: string;
  rev: number;
  start: [number, number]; // block index, UTF-16 offset in its text node
  end: [number, number];
  want: [number, number] | null; // (offset, length) in scalars
}

// Revision 4, block 0 at 0, block 1 at 15 (all BMP: UTF-16 = scalars):
// س0 َ1 ط2 ْ3 ر4 ٌ5 _6 أ7 َ8 و9 ّ10 َ11 ل12 ُ13 LF14
// E15 n16 g17 l18 i19 s20 h21 _22 f23 i24 r25 s26 t27 ,28 _29 ث30 ُ31 م32 ّ33 َ34 _35
// ع36 َ37 ر38 َ39 ب40 ِ41 ي42 ّ43 ٌ44 _45 3₄₆ .47 1₄₈ 4₄₉
// Revision 5: ك0 َ1 ت2 َ3 ب4 َ5 _6 ا7 ل8 ْ9 ع10 ِ11 ل12 ْ13 م14 َ15 _16 ل17 ا18 _19
// Revision 3, scalars → UTF-16: FEFF0 ب1 ZWJ2 ب3 _4 ب5 ZWNJ6 ب7 _8 ك9 … ٌ16 FEFF17 _18
// U+0600₁₉ ١20 ٢21 ٣22 _23 𞸀(24,25) 𞸁(26,27) _28 👨(29,30) ZWJ31 👩(32,33) ZWJ34 👧(35,36) _37
// in scalars: 𞸀24 𞸁25 _26 👨27 ZWJ28 👩29 ZWJ30 👧31.
// Revision 6, block 0 at 0, block 1 at 7 (CR LF is one separator):
// ب0 َ1 ا2 ب3 ٌ4 CR5 LF6 L7 a8 t9 …
const CASES: Case[] = [
  { name: "letter without its fatha", rev: 4, start: [0, 0], end: [0, 1], want: [0, 2] },
  { name: "inside shadda cluster to inside damma cluster", rev: 4, start: [0, 10], end: [0, 13], want: [9, 5] },
  { name: "across the paragraph break", rev: 4, start: [0, 12], end: [1, 3], want: [12, 6] },
  { name: "Arabic after Latin, ends inside clusters", rev: 4, start: [1, 16], end: [1, 28], want: [30, 15] },
  { name: "mixed direction run", rev: 4, start: [1, 7], end: [1, 21], want: [22, 14] },
  { name: "first half of the lam-alif ligature", rev: 5, start: [0, 17], end: [0, 18], want: [17, 1] },
  { name: "second half of the lam-alif ligature", rev: 5, start: [0, 18], end: [0, 19], want: [18, 1] },
  { name: "from inside a surrogate pair", rev: 3, start: [0, 25], end: [0, 28], want: [24, 2] },
  { name: "inside a ZWJ emoji sequence", rev: 3, start: [0, 30], end: [0, 33], want: [27, 5] },
  { name: "Prepend U+0600 alone", rev: 3, start: [0, 19], end: [0, 20], want: [19, 2] },
  { name: "ZWJ alone", rev: 3, start: [0, 2], end: [0, 3], want: [1, 2] },
  { name: "leading BOM alone", rev: 3, start: [0, 0], end: [0, 1], want: [0, 1] },
  { name: "across CR LF, start inside a cluster", rev: 6, start: [0, 4], end: [1, 2], want: [3, 6] },
  { name: "collapsed selection", rev: 4, start: [0, 3], end: [0, 3], want: null },
];

export async function criterion4(host: HTMLElement): Promise<SuiteResult> {
  const failures: string[] = [];
  const sel = window.getSelection()!;
  let loaded = -1;
  let blocks: HTMLElement[] = [];
  for (const c of CASES) {
    if (c.rev !== loaded) {
      blocks = (await loadRevision(host, c.rev)).blocks;
      loaded = c.rev;
    }
    const range = document.createRange();
    range.setStart(blocks[c.start[0]]!.firstChild!, c.start[1]);
    range.setEnd(blocks[c.end[0]]!.firstChild!, c.end[1]);
    sel.removeAllRanges();
    sel.addRange(range);
    const r = sel.getRangeAt(0);
    const s16 = revisionOffset(r.startContainer, r.startOffset);
    const e16 = revisionOffset(r.endContainer, r.endOffset);
    const got =
      s16 === null || e16 === null
        ? null
        : await invoke<[number, number] | null>("passage", { i: c.rev, start16: s16, end16: e16 });
    if (JSON.stringify(got) !== JSON.stringify(c.want)) {
      failures.push(`${c.name}: UTF-16 [${s16}, ${e16}) → ${JSON.stringify(got)}, want ${JSON.stringify(c.want)}`);
    }
  }
  sel.removeAllRanges();
  return { ok: failures.length === 0, cases: CASES.length, failures };
}

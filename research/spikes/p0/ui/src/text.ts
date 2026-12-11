// Display of a TextRevision: one block per paragraph, each with its own
// direction by the first strong character (dir="auto"), as UAX #9 paragraphs.
// A paragraph ends at each Bidi_Class = B scalar, the set of has_B in A1-r5
// Def. 4.3 that inline_safe of the core uses (core/src/bidi.rs); CR LF is one
// separator (UAX #9 BD8). The text node of a block is exactly the paragraph's
// scalars, without its separator; data-start16 is its UTF-16 offset in the
// revision text.

/** U+000A, U+000D, U+001C, U+001D, U+001E, U+0085, U+2029: all in the BMP. */
const SEPARATORS = new Set([0x0a, 0x0d, 0x1c, 0x1d, 0x1e, 0x85, 0x2029]);

export interface Paragraph {
  /** UTF-16 offset of the paragraph in the text. */
  start16: number;
  text: string;
}

/** The paragraphs of `text`, separators left out; n separators give n + 1. */
export function paragraphs(text: string): Paragraph[] {
  const out: Paragraph[] = [];
  let start = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charCodeAt(i);
    if (!SEPARATORS.has(c)) continue;
    out.push({ start16: start, text: text.slice(start, i) });
    if (c === 0x0d && text.charCodeAt(i + 1) === 0x0a) i++;
    start = i + 1;
  }
  out.push({ start16: start, text: text.slice(start) });
  return out;
}

export function renderRevision(host: HTMLElement, text: string): HTMLElement[] {
  host.replaceChildren();
  return paragraphs(text).map(({ start16, text: para }) => {
    const p = document.createElement("p");
    p.dir = "auto";
    p.className = "rev";
    p.dataset.start16 = String(start16);
    p.append(document.createTextNode(para));
    host.append(p);
    return p;
  });
}

/** UTF-16 offset in the revision text of a DOM position inside a block, or null. */
export function revisionOffset(node: Node, offset: number): number | null {
  const p = node.nodeType === Node.TEXT_NODE ? node.parentElement : (node as Element);
  if (!(p instanceof HTMLElement) || p.dataset.start16 === undefined) return null;
  const base = Number(p.dataset.start16);
  if (node.nodeType === Node.TEXT_NODE) return base + offset;
  // An element position: before or after its single text node.
  return base + (offset === 0 ? 0 : (p.firstChild?.textContent?.length ?? 0));
}

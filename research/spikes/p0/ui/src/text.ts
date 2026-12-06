// Display of a TextRevision: one block per paragraph (split at LF and U+2029),
// each with its own direction by the first strong character (dir="auto"), as
// UAX #9 paragraphs. The text node of a block is exactly the paragraph's
// scalars; data-start16 is its UTF-16 offset in the revision text.

const SEPARATORS = /[\n\u2029]/;

export function renderRevision(host: HTMLElement, text: string): HTMLElement[] {
  host.replaceChildren();
  const blocks: HTMLElement[] = [];
  let start = 0;
  for (const para of text.split(SEPARATORS)) {
    const p = document.createElement("p");
    p.dir = "auto";
    p.className = "rev";
    p.dataset.start16 = String(start);
    p.append(document.createTextNode(para));
    host.append(p);
    blocks.push(p);
    start += para.length + 1; // the separator is one UTF-16 unit
  }
  return blocks;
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

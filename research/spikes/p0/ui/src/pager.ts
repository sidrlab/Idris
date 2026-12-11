// Page and zoom steps of the PDF page in the interactive mode (#48). Pages
// are indices from 0; a zoom is the page width as a multiple of the window's.

export const ZOOMS = [0.5, 0.75, 1, 1.5, 2, 3] as const;

/** The page `by` pages from `page`, inside 0..pages - 1. */
export function turnPage(page: number, by: number, pages: number): number {
  return Math.min(Math.max(page + by, 0), pages - 1);
}

/** The index of a page number typed by the user (from 1), clamped to the
 * document, or null if it is not a whole number. */
export function pageFromInput(s: string, pages: number): number | null {
  const t = s.trim();
  if (!/^[0-9]+$/.test(t)) return null;
  return Math.min(Math.max(Number(t) - 1, 0), pages - 1);
}

/** The next zoom level up (+1) or down (-1) from `zoom`, a level of ZOOMS. */
export function zoomStep(zoom: number, dir: 1 | -1): number {
  const i = ZOOMS.findIndex((z) => z === zoom);
  return ZOOMS[Math.min(Math.max(i + dir, 0), ZOOMS.length - 1)]!;
}

// Criterion 2: the binary IPC response of a rendered page (core/src/frame.rs).
// A 20-byte header of u32 little-endian fields — width, height, page load,
// render and copy times in µs — then the RGBA rows, top to bottom.

export const HEADER_LEN = 20;

export interface Frame {
  width: number;
  height: number;
  pageUs: number;
  renderUs: number;
  copyUs: number;
  /** A view into the response buffer, ready for `new ImageData`. */
  pixels: Uint8ClampedArray<ArrayBuffer>;
}

export function decodeFrame(buf: ArrayBuffer): Frame {
  if (buf.byteLength < HEADER_LEN) throw new Error(`frame of ${buf.byteLength} bytes`);
  const v = new DataView(buf);
  const u = (i: number): number => v.getUint32(i * 4, true);
  const [width, height] = [u(0), u(1)];
  const want = width * height * 4;
  const got = buf.byteLength - HEADER_LEN;
  if (got !== want) throw new Error(`frame ${width}×${height} needs ${want} pixel bytes, has ${got}`);
  return {
    width,
    height,
    pageUs: u(2),
    renderUs: u(3),
    copyUs: u(4),
    pixels: new Uint8ClampedArray(buf, HEADER_LEN, want),
  };
}

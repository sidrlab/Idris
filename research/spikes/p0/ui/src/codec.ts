// Canonical encoding of Entry and QuoteOut by A1-r5 §15, on the interface side.
// Text is a JS string (UTF-16); u64 is bigint; a digest is 32 bytes.

export const SCHEMA = 1n;

export type Digest = Uint8Array;

export interface Entry {
  rev: Digest;
  rlen: bigint | null;
  obj: Digest;
  base: bigint;
  txt: string;
  cl: string;
  cr: string;
  att: bigint[];
  orig: Digest;
}

export type PageSt =
  | { kind: "NoClaim" }
  | { kind: "Verified"; fac: Digest; pages: bigint[]; anchors: Digest[] }
  | { kind: "TextOnly"; fac: Digest };

export interface Quote {
  pid: bigint;
  txt: string;
  ev: Digest;
  off: bigint;
  len: bigint;
  rev: Digest;
  obj: Digest;
  orig: Digest;
  aoff: bigint;
  kid: Digest;
  ppid: Digest;
  page: PageSt;
  vu: bigint;
}

export type DecodeReason = "Truncated" | "Trailing" | "Tag" | "Schema" | "Utf8";

export class DecodeError extends Error {
  reason: DecodeReason;
  constructor(reason: DecodeReason) {
    super(reason);
    this.reason = reason;
  }
}

/** Value outside the encodable domain Enc (A1-r5, Def. 15.2). */
export class EncodeError extends Error {}

const DS_ENTRY = "idris:e0:entry";
const DS_QUOTE = "idris:e0:quote";
const U64_MAX = (1n << 64n) - 1n;

// ignoreBOM keeps a leading U+FEFF as text; fatal rejects overlong forms and
// encoded surrogates (RFC 3629).
const utf8Decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const utf8Encoder = new TextEncoder();

class Enc {
  private chunks: Uint8Array[] = [];
  private size = 0;

  static obj(tag: string): Enc {
    const e = new Enc();
    e.bytes(utf8Encoder.encode(tag));
    e.u64(SCHEMA);
    return e;
  }
  raw(b: Uint8Array): void {
    this.chunks.push(b);
    this.size += b.length;
  }
  byte(n: number): void {
    this.raw(Uint8Array.of(n));
  }
  u64(n: bigint): void {
    if (n < 0n || n > U64_MAX) throw new EncodeError(`u64 out of range: ${n}`);
    const b = new Uint8Array(8);
    new DataView(b.buffer).setBigUint64(0, n);
    this.raw(b);
  }
  bytes(b: Uint8Array): void {
    this.u64(BigInt(b.length));
    this.raw(b);
  }
  text(t: string): void {
    // TextEncoder would silently turn a lone surrogate into U+FFFD.
    if (!t.isWellFormed()) throw new EncodeError("text has a lone surrogate");
    this.bytes(utf8Encoder.encode(t));
  }
  digest(d: Digest): void {
    if (d.length !== 32) throw new EncodeError("digest is not 32 bytes");
    this.raw(d);
  }
  optU64(v: bigint | null): void {
    if (v === null) {
      this.byte(0);
    } else {
      this.byte(1);
      this.u64(v);
    }
  }
  listU64(xs: bigint[]): void {
    this.u64(BigInt(xs.length));
    for (const x of xs) this.u64(x);
  }
  listDigest(xs: Digest[]): void {
    this.u64(BigInt(xs.length));
    for (const x of xs) this.digest(x);
  }
  done(): Uint8Array {
    const out = new Uint8Array(this.size);
    let at = 0;
    for (const c of this.chunks) {
      out.set(c, at);
      at += c.length;
    }
    return out;
  }
}

class Dec {
  private at = 0;
  private b: Uint8Array;
  private view: DataView;

  constructor(b: Uint8Array) {
    this.b = b;
    this.view = new DataView(b.buffer, b.byteOffset, b.byteLength);
  }
  static obj(b: Uint8Array, tag: string): Dec {
    const d = new Dec(b);
    const t = d.bytes();
    const want = utf8Encoder.encode(tag);
    if (t.length !== want.length || t.some((x, i) => x !== want[i])) {
      throw new DecodeError("Tag");
    }
    if (d.u64() !== SCHEMA) throw new DecodeError("Schema");
    return d;
  }
  private left(): number {
    return this.b.length - this.at;
  }
  take(n: bigint): Uint8Array {
    if (n > BigInt(this.left())) throw new DecodeError("Truncated");
    const out = this.b.slice(this.at, this.at + Number(n));
    this.at += Number(n);
    return out;
  }
  byte(): number {
    if (this.left() < 1) throw new DecodeError("Truncated");
    return this.b[this.at++]!;
  }
  u64(): bigint {
    if (this.left() < 8) throw new DecodeError("Truncated");
    const n = this.view.getBigUint64(this.at);
    this.at += 8;
    return n;
  }
  bytes(): Uint8Array {
    return this.take(this.u64());
  }
  text(): string {
    const b = this.bytes();
    try {
      return utf8Decoder.decode(b);
    } catch {
      throw new DecodeError("Utf8");
    }
  }
  digest(): Digest {
    return this.take(32n);
  }
  optU64(): bigint | null {
    switch (this.byte()) {
      case 0:
        return null;
      case 1:
        return this.u64();
      default:
        throw new DecodeError("Tag");
    }
  }
  /** Element count, rejected before allocating if the input cannot hold it. */
  count(min: number): number {
    const n = this.u64();
    if (n * BigInt(min) > BigInt(this.left())) throw new DecodeError("Truncated");
    return Number(n);
  }
  listU64(): bigint[] {
    return Array.from({ length: this.count(8) }, () => this.u64());
  }
  listDigest(): Digest[] {
    return Array.from({ length: this.count(32) }, () => this.digest());
  }
  end<T>(v: T): T {
    if (this.left() !== 0) throw new DecodeError("Trailing");
    return v;
  }
}

export function encodeEntry(e: Entry): Uint8Array {
  const w = Enc.obj(DS_ENTRY);
  w.digest(e.rev);
  w.optU64(e.rlen);
  w.digest(e.obj);
  w.u64(e.base);
  w.text(e.txt);
  w.text(e.cl);
  w.text(e.cr);
  w.listU64(e.att);
  w.digest(e.orig);
  return w.done();
}

export function decodeEntry(b: Uint8Array): Entry {
  const d = Dec.obj(b, DS_ENTRY);
  // Object literal fields are evaluated in source order, which is the schema order.
  return d.end({
    rev: d.digest(),
    rlen: d.optU64(),
    obj: d.digest(),
    base: d.u64(),
    txt: d.text(),
    cl: d.text(),
    cr: d.text(),
    att: d.listU64(),
    orig: d.digest(),
  });
}

export function encodeQuote(q: Quote): Uint8Array {
  const w = Enc.obj(DS_QUOTE);
  w.u64(q.pid);
  w.text(q.txt);
  w.digest(q.ev);
  w.u64(q.off);
  w.u64(q.len);
  w.digest(q.rev);
  w.digest(q.obj);
  w.digest(q.orig);
  w.u64(q.aoff);
  w.digest(q.kid);
  w.digest(q.ppid);
  switch (q.page.kind) {
    case "NoClaim":
      w.byte(0);
      break;
    case "Verified":
      w.byte(1);
      w.digest(q.page.fac);
      w.listU64(q.page.pages);
      w.listDigest(q.page.anchors);
      break;
    case "TextOnly":
      w.byte(2);
      w.digest(q.page.fac);
      break;
  }
  w.u64(q.vu);
  return w.done();
}

function decodePage(d: Dec): PageSt {
  switch (d.byte()) {
    case 0:
      return { kind: "NoClaim" };
    case 1:
      return { kind: "Verified", fac: d.digest(), pages: d.listU64(), anchors: d.listDigest() };
    case 2:
      return { kind: "TextOnly", fac: d.digest() };
    default:
      throw new DecodeError("Tag");
  }
}

export function decodeQuote(b: Uint8Array): Quote {
  const d = Dec.obj(b, DS_QUOTE);
  return d.end({
    pid: d.u64(),
    txt: d.text(),
    ev: d.digest(),
    off: d.u64(),
    len: d.u64(),
    rev: d.digest(),
    obj: d.digest(),
    orig: d.digest(),
    aoff: d.u64(),
    kid: d.digest(),
    ppid: d.digest(),
    page: decodePage(d),
    vu: d.u64(),
  });
}

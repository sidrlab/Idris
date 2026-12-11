// Criterion 1, seam 1c: Rust encodes Entry and Quote (A1 §15); the interface
// decodes them into its own types (text as a JS string), encodes them back and
// returns them over Tauri IPC; Rust compares bytes and digest with the original.
import { decodeEntry, decodeQuote, encodeEntry, encodeQuote } from "./codec.ts";
import { invoke, type SuiteResult } from "./ipc.ts";

interface Check {
  bytes_equal: boolean;
  digest_equal: boolean;
  rust_decodes: boolean;
  len: number;
  /** How the body came over IPC: "raw" (desktop), "json" (Android, postMessage). */
  transport: string;
}

const KINDS = [
  { kind: 0, name: "entry", there: (b: Uint8Array) => encodeEntry(decodeEntry(b)) },
  { kind: 1, name: "quote", there: (b: Uint8Array) => encodeQuote(decodeQuote(b)) },
] as const;

export async function criterion1(): Promise<SuiteResult> {
  const counts = await invoke<[number, number]>("vector_counts");
  const failures: string[] = [];
  let cases = 0;
  let bytes = 0;
  const transport: Record<string, number> = {};
  for (const { kind, name, there } of KINDS) {
    for (let i = 0; i < counts[kind]!; i++) {
      cases++;
      const original = new Uint8Array(await invoke<ArrayBuffer>("vector", { kind, i }));
      let back: Uint8Array;
      try {
        back = there(original);
      } catch (e) {
        failures.push(`${name} ${i}: interface codec: ${String(e)}`);
        continue;
      }
      const body = new Uint8Array(9 + back.length);
      body[0] = kind;
      new DataView(body.buffer).setBigUint64(1, BigInt(i));
      body.set(back, 9);
      const c = await invoke<Check>("check_vector", body);
      bytes += c.len;
      transport[c.transport] = (transport[c.transport] ?? 0) + 1;
      if (!c.bytes_equal || !c.digest_equal || !c.rust_decodes) {
        failures.push(`${name} ${i}: ${JSON.stringify(c)}`);
      }
    }
  }
  return { ok: failures.length === 0 && cases > 0, cases, failures, notes: { bytes, transport } };
}

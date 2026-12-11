import { bench } from "./bench.ts";
import { criterion1 } from "./criterion1.ts";
import { criterion3 } from "./criterion3.ts";
import { criterion4 } from "./criterion4.ts";
import { inputMode } from "./inputmode.ts";
import { interactive } from "./interactive.ts";
import { invoke, progress, type ModeInfo, type SuiteResult } from "./ipc.ts";

const out = document.getElementById("log")!;
const host = document.getElementById("app")!;
const log = (s: string): void => {
  out.textContent += s + "\n";
};

async function selftest(info: ModeInfo): Promise<void> {
  const suites: Record<string, SuiteResult> = {};
  const runs = [
    ["criterion1", () => criterion1()],
    ["criterion3", () => criterion3(host)],
    ["criterion4", () => criterion4(host)],
  ] as const;
  for (const [name, run] of runs) {
    progress(`${name} start`);
    try {
      suites[name] = await run();
    } catch (e) {
      suites[name] = { ok: false, cases: 0, failures: [`threw: ${String(e)}`] };
    }
    log(`${name}: ${suites[name]!.ok ? "ok" : "FAIL"} (${suites[name]!.cases} cases)`);
    progress(`${name} ${suites[name]!.ok ? "ok" : "FAIL"}`);
  }
  const ok = Object.values(suites).every((s) => s.ok);
  const report = { ok, env: { ...info, userAgent: navigator.userAgent }, suites };
  await invoke("report", new TextEncoder().encode(JSON.stringify(report)));
}

/** Criterion 2 (bench.ts); the report's `ok` says the bench ran and every
 * page shown passed its check, not that the times are under 1 s. */
async function runBench(info: ModeInfo): Promise<void> {
  const env = {
    ...info,
    userAgent: navigator.userAgent,
    devicePixelRatio,
    window: [innerWidth, innerHeight],
  };
  let report: object;
  try {
    const b = await bench(host);
    report = { ok: b.ok, env, bench: b };
  } catch (e) {
    report = { ok: false, env, failures: [`threw: ${String(e)}`] };
  }
  progress("bench done");
  await invoke("report", new TextEncoder().encode(JSON.stringify(report)));
}

async function main(): Promise<void> {
  const info = await invoke<ModeInfo>("mode");
  log(`mode ${info.mode}, ${info.os}, webview ${info.webview}, Unicode ${info.unicode}`);
  if (info.mode === "selftest") await selftest(info);
  if (info.mode === "bench") await runBench(info);
  if (info.mode === "input") await inputMode(host, info);
  if (info.mode === "interactive") await interactive(host, info);
}

main().catch((e) => log(`error: ${String(e)}`));

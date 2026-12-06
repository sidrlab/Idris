import { criterion1 } from "./criterion1.ts";
import { invoke, type ModeInfo, type SuiteResult } from "./ipc.ts";

const out = document.getElementById("log")!;
const log = (s: string): void => {
  out.textContent += s + "\n";
};

async function selftest(info: ModeInfo): Promise<void> {
  const suites: Record<string, SuiteResult> = {};
  for (const [name, run] of [["criterion1", criterion1]] as const) {
    try {
      suites[name] = await run();
    } catch (e) {
      suites[name] = { ok: false, cases: 0, failures: [`threw: ${String(e)}`] };
    }
    log(`${name}: ${suites[name]!.ok ? "ok" : "FAIL"} (${suites[name]!.cases} cases)`);
  }
  const ok = Object.values(suites).every((s) => s.ok);
  const report = { ok, env: { ...info, userAgent: navigator.userAgent }, suites };
  await invoke("report", new TextEncoder().encode(JSON.stringify(report)));
}

async function main(): Promise<void> {
  const info = await invoke<ModeInfo>("mode");
  log(`mode ${info.mode}, ${info.os}, webview ${info.webview}, Unicode ${info.unicode}`);
  if (info.mode === "selftest") await selftest(info);
}

main().catch((e) => log(`error: ${String(e)}`));

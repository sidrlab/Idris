// Tauri IPC through the global API (app.withGlobalTauri): no bundler and no
// @tauri-apps/api package in the interface.

type InvokeFn = <T>(cmd: string, args?: unknown, options?: unknown) => Promise<T>;

declare global {
  interface Window {
    __TAURI__: { core: { invoke: InvokeFn } };
  }
}

export const invoke: InvokeFn = (cmd, args, options) =>
  window.__TAURI__.core.invoke(cmd, args, options);

export interface ModeInfo {
  mode: "interactive" | "selftest" | "bench";
  os: string;
  unicode: string;
  webview: string;
}

export interface SuiteResult {
  ok: boolean;
  cases: number;
  failures: string[];
  notes?: Record<string, unknown>;
}

const t0 = performance.now();
/** Progress line on the Rust side's stdout, with ms since start. */
export function progress(msg: string): void {
  void invoke("progress", { msg: `${(performance.now() - t0).toFixed(0)} ms ${msg}` });
}

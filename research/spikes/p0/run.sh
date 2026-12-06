#!/usr/bin/env bash
# Checks a committed revision of the spike on a clean copy of its exact SHA
# (git worktree, as tools/reproduce-at.sh of the mechanization does): pinned
# downloads, Rust tests, interface tests, the app build and its self-test of
# criteria 1, 3 and 4 (README). Uncommitted edits are never checked.
#
# Usage: ./run.sh <platform> [<rev>]      platform: linux | macos | windows
#                                         rev: default HEAD
# Result: out/<platform>-<sha>.json (self-test) and out/<platform>-<sha>.log
# (the whole run) in this folder. Exit status 0 only if every step passed.
#
# Heavy state lives outside the copy, in $IDRIS_SPIKE_CACHE (default
# ~/.cache/idris-spike-p0): the Cargo target directory (Cargo rebuilds what
# changed by its fingerprints of the sources) and the pinned downloads (each
# checked by sha256 on every use, fetch.sh). npm packages come from the npm
# cache: npm ci --prefer-offline.
set -euo pipefail

SELFTEST_TIMEOUT=900 # seconds; the self-test takes a few seconds on Linux

die() { echo "run.sh: $*" >&2; exit 2; }

host_os() {
  case "$(uname -s)" in
    Linux) echo linux ;;
    Darwin) echo macos ;;
    MINGW* | MSYS* | CYGWIN*) echo windows ;;
    *) echo "unknown: $(uname -s)" ;;
  esac
}

# run_with_timeout SECONDS CMD...: the exit status of CMD, or that of its kill.
# Portable (macOS has no timeout(1)); the watchdog ends within 1 s of CMD.
run_with_timeout() {
  local secs=$1
  shift
  "$@" &
  local pid=$! st=0
  (
    for ((i = 0; i < secs; i++)); do
      sleep 1
      kill -0 "$pid" 2>/dev/null || exit 0
    done
    echo "run.sh: timeout after ${secs}s" >&2
    kill "$pid"
  ) &
  local dog=$!
  wait "$pid" || st=$?
  wait "$dog" || true
  return "$st"
}

# Steps in the clean copy; this function is read from the checked revision.
steps() {
  local platform=$1 json=$2 t0
  t0=$(date +%s)
  step() { echo; echo "== $* (+$(($(date +%s) - t0))s)"; }
  cd "$(dirname "$0")"

  step "revision $(git rev-parse HEAD), platform $platform"
  [ "$(host_os)" = "$platform" ] || die "platform $platform on a $(host_os) host"
  uname -srm; rustc --version; cargo --version; node --version; npm --version
  [ "$(node --version)" = "v$(cat .node-version)" ] ||
    die "node $(node --version), want v$(cat .node-version) (.node-version)"

  step "pinned downloads (fetch.sh)"
  ./fetch.sh

  step "Rust tests"
  if [ "$platform" = linux ]; then
    echo "fribidi-check (criterion 3(г) against GNU FriBidi) runs: Linux"
    cargo test --workspace --locked
  else
    echo "SKIP fribidi-check (criterion 3(г) against GNU FriBidi): Linux only, host is $platform"
    cargo test --workspace --locked --exclude fribidi-check
  fi

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "interface tests"
  npm run test:ui

  step "app build (Tauri CLI from the lockfile)"
  local exe=spike-app
  [ "$platform" = windows ] && exe=spike-app.exe
  local bin=$CARGO_TARGET_DIR/debug/$exe
  rm -f "$bin" # the binary run below is the one this build links
  node_modules/.bin/tauri build --ci --debug --no-bundle -- --locked

  step "self-test of criteria 1, 3, 4"
  if [ "$platform" = linux ] && [ -z "${DISPLAY:-}${WAYLAND_DISPLAY:-}" ]; then
    die "no display for the app window (DISPLAY, WAYLAND_DISPLAY); try xvfb-run"
  fi
  local st=0
  IDRIS_SPIKE_MODE=selftest IDRIS_SPIKE_OUT=$json run_with_timeout "$SELFTEST_TIMEOUT" "$bin" || st=$?
  echo "app exit status $st"
  [ -f "$json" ] || die "no self-test result $json"
  # The result counts only with all three suites present and ok.
  node -e '
    const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
    console.log(`webview ${r.env.webview}, Unicode ${r.env.unicode}, ${r.env.os}`);
    let ok = r.ok === true;
    for (const k of ["criterion1", "criterion3", "criterion4"]) {
      const s = r.suites[k];
      console.log(`${k}: ${s ? (s.ok ? "ok" : "FAIL") + ` (${s.cases} cases)` : "MISSING"}`);
      if (!s || s.ok !== true) ok = false;
      for (const f of (s?.failures ?? []).slice(0, 5)) console.log(`  ${f}`);
    }
    process.exit(ok ? 0 : 1);
  ' "$json"
  [ "$st" = 0 ] || die "the app exited with $st"
  step "all steps passed"
}

if [ "${1:-}" = --steps ]; then
  shift
  steps "$@"
  exit
fi

# Bootstrap, from the working folder: the copy, the log and the exit status.
platform=${1:?usage: run.sh <platform> [<rev>]}
rev=${2:-HEAD}
case $platform in
  linux | macos | windows) ;;
  android) die "android is not supported yet" ;;
  *) die "unknown platform $platform (linux, macos, windows)" ;;
esac
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
sub=${here#"$root"/}
sha=$(git -C "$root" rev-parse --verify "$rev^{commit}")
cache=${IDRIS_SPIKE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/idris-spike-p0}
mkdir -p "$here/out" "$cache"
log=$here/out/$platform-$sha.log
json=$here/out/$platform-$sha.json
rm -f "$log" "$json"

echo "Revision $rev = $sha"
if [ -n "$(git -C "$root" status --porcelain)" ]; then
  echo "Note: uncommitted changes in the working folder are not checked"
fi

tmp=$(mktemp -d)
copy=$tmp/copy
trap 'git -C "$root" worktree remove --force "$copy" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
git -C "$root" worktree add --quiet --detach "$copy" "$sha"
[ -f "$copy/$sub/run.sh" ] || die "no $sub/run.sh at $sha"

start=$(date +%s)
set +e
CARGO_TARGET_DIR=$cache/target IDRIS_SPIKE_DOWNLOADS=$cache/downloads \
  bash "$copy/$sub/run.sh" --steps "$platform" "$json" 2>&1 | tee "$log"
st=${PIPESTATUS[0]}
set -e
secs=$(($(date +%s) - start))
if [ "$st" = 0 ]; then verdict=PASS; else verdict="FAIL (exit $st)"; fi
echo "Finished in ${secs}s" | tee -a "$log"
echo "$platform $sha: $verdict" | tee -a "$log"
echo "Log: $log"
[ -f "$json" ] && echo "Result: $json"
exit "$st"

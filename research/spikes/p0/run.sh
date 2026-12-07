#!/usr/bin/env bash
# Runs a committed revision of the spike on a clean copy of its exact SHA
# (git worktree, as tools/reproduce-at.sh of the mechanization does).
# Uncommitted edits are never run.
#
# Usage: ./run.sh <platform> [<rev> [selftest|bench]]
#   platform: linux | macos | windows; rev: default HEAD
#   selftest (default): pinned downloads without PDFium, Rust tests, interface
#     tests, the app build and its self-test of criteria 1, 3 and 4 (README);
#     the app runs without the PDFium library and does not link it.
#   bench (Linux only so far): criterion 2 in the release app on the synthetic
#     PDFs of gen-data.sh, taken from the data cache (below).
# Result: out/<platform>-<sha>[-bench].json and .log (the whole run) in this
# folder. Exit status 0 only if every step passed; bench times over 1 s do not
# fail a Linux run (criterion 2 is measured on the phone).
#
# Heavy state lives outside the copy, in $IDRIS_SPIKE_CACHE (default
# ~/.cache/idris-spike-p0): the Cargo target directory (Cargo rebuilds what
# changed by its fingerprints of the sources), the pinned downloads (each
# checked by sha256 on every use, fetch.sh) and the bench data: data/<key>,
# where <key> is a hash of the generator inputs (data_key), generated on a
# miss and checked against its SHA256SUMS on a hit. npm packages come from
# the npm cache: npm ci --prefer-offline.
set -euo pipefail

SELFTEST_TIMEOUT=900 # seconds; the self-test takes a few seconds on Linux
BENCH_TIMEOUT=1800   # seconds
DATA_PAGES=500       # pages of the bench PDFs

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

sha256() { sha256sum "$@" | cut -d' ' -f1; }

# Sets KEY_TEXT to the inputs the bench data depend on, one per line; its
# sha256 names the cache entry. Generator and script sources by git object id.
# Each value is an assignment of its own, so a failure stops the run (set -e)
# instead of leaving a field empty.
data_key() {
  local f id amiri pdfium rustc tools
  KEY_TEXT=
  for f in datagen gen-data.sh Cargo.lock rust-toolchain.toml; do
    id=$(git rev-parse "HEAD:./$f")
    KEY_TEXT+="$f $id"$'\n'
  done
  amiri=$(sha256 vendor/Amiri-1.003.zip)
  pdfium=$(sha256 vendor/pdfium-linux-x64.tgz)
  rustc=$(rustc --version)
  tools=$(./gen-data.sh --tools)
  KEY_TEXT+="pages $DATA_PAGES"$'\n'"amiri $amiri"$'\n'"pdfium $pdfium"$'\n'"tool $rustc"$'\n'
  KEY_TEXT+=$(sed 's/^/tool /' <<<"$tools")
}

# Sets DATA_DIR to the cache entry of the bench data, generated on a miss
# (into .part, then renamed) or its sums checked on a hit (DATA_CACHE = hit,
# miss).
data() {
  local keytext key dir
  data_key
  keytext=$KEY_TEXT
  printf '%s\n' "$keytext"
  key=$(printf '%s\n' "$keytext" | sha256 -)
  dir=$IDRIS_SPIKE_DATA_CACHE/${key:0:16}
  if [ -d "$dir" ]; then
    echo "cache hit: $dir"
    [ "$(cat "$dir/key.txt")" = "$keytext" ] || die "data cache $dir: key.txt differs from the key"
    (cd "$dir" && sha256sum --quiet --strict -c SHA256SUMS) ||
      die "data cache $dir: a sum does not match; remove the directory to generate the data again"
    DATA_CACHE=hit
  else
    echo "cache miss: $DATA_PAGES pages into $dir"
    rm -rf "$dir.part"
    ./gen-data.sh "$DATA_PAGES" "$dir.part"
    printf '%s\n' "$keytext" >"$dir.part/key.txt"
    (cd "$dir.part" && sha256sum -- * >SHA256SUMS)
    mv "$dir.part" "$dir"
    DATA_CACHE=miss
  fi
  cat "$dir/SHA256SUMS"
  DATA_DIR=$dir
}

# Criterion 2 on the synthetic PDFs, release build (Linux only so far).
bench_steps() {
  local json=$1
  step "pinned downloads (fetch.sh)"
  ./fetch.sh

  step "bench data (cache by the generator inputs, gen-data.sh)"
  data

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "app build, release (Tauri CLI from the lockfile)"
  local bin=$CARGO_TARGET_DIR/release/spike-app
  rm -f "$bin"
  node_modules/.bin/tauri build --ci --no-bundle -- --locked

  step "bench of criterion 2"
  local st=0
  IDRIS_SPIKE_MODE=bench IDRIS_SPIKE_OUT=$json \
    IDRIS_SPIKE_PDFIUM=$PWD/vendor/pdfium-linux-x64/lib/libpdfium.so \
    IDRIS_SPIKE_DATA=$DATA_DIR run_with_timeout "$BENCH_TIMEOUT" "$bin" || st=$?
  echo "app exit status $st"
  [ -f "$json" ] || die "no bench result $json"
  # The data the bench ran on, into the result; then a summary.
  node -e '
    const fs = require("fs");
    const [json, dir, status] = process.argv.slice(1);
    const r = JSON.parse(fs.readFileSync(json, "utf8"));
    const lines = (f) => fs.readFileSync(`${dir}/${f}`, "utf8").trim().split("\n");
    r.data = {
      dir, cache: status, key: lines("key.txt"),
      sha256: Object.fromEntries(lines("SHA256SUMS").map((l) => l.split(/ +/).reverse())),
    };
    fs.writeFileSync(json, JSON.stringify(r, null, 1) + "\n");
    console.log(`webview ${r.env.webview}, ${r.env.os}, window ${r.env.window}, dpr ${r.env.devicePixelRatio}`);
    const ms = (s) => `median ${s.median?.toFixed(1)} max ${s.max?.toFixed(1)} ms, ${s.under}/${s.n} < ${r.bench?.limitMs} ms`;
    for (const f of r.bench?.files ?? []) {
      console.log(`${f.name}: ${f.pages} pages, goto page ${f.gotoPage}`);
      console.log(`  open  ${ms(f.open.totalMs)}`);
      console.log(`  goto  ${ms(f.goto.totalMs)}`);
      for (const [k, z] of Object.entries(f.zoom)) console.log(`  zoom ${k}× ${ms(z.totalMs)}`);
      console.log(`  decode ${f.decode.imagesPerPage} image(s)/page, ${f.decode.widthPx} px: page 1 ${ms(f.decode.firstMs)}`);
      console.log(`         goto page ${ms(f.decode.gotoMs)}`);
    }
    const t = r.bench?.textLayer;
    if (t) console.log(`text layer: ${t.equalPages}/${t.pages} pages equal to the source`);
    for (const f of r.failures ?? r.bench?.failures ?? []) console.log(`  ${f}`);
    console.log(`page checks: ${r.ok === true ? "ok" : "FAIL"}`);
    process.exit(r.ok === true ? 0 : 1);
  ' "$json" "$DATA_DIR" "$DATA_CACHE"
  [ "$st" = 0 ] || die "the app exited with $st"
}

# Steps in the clean copy; these functions are read from the checked revision.
steps() {
  local platform=$1 json=$2 mode=${3:-selftest} t0
  t0=$(date +%s)
  step() { echo; echo "== $* (+$(($(date +%s) - t0))s)"; }
  cd "$(dirname "$0")"

  step "revision $(git rev-parse HEAD), platform $platform, $mode"
  [ "$(host_os)" = "$platform" ] || die "platform $platform on a $(host_os) host"
  if [ "$platform" = linux ] && [ -z "${DISPLAY:-}${WAYLAND_DISPLAY:-}" ]; then
    die "no display for the app window (DISPLAY, WAYLAND_DISPLAY); try xvfb-run"
  fi
  uname -srm; rustc --version; cargo --version; node --version; npm --version
  [ "$(node --version)" = "v$(cat .node-version)" ] ||
    die "node $(node --version), want v$(cat .node-version) (.node-version)"

  if [ "$mode" = bench ]; then
    bench_steps "$json"
    step "all steps passed"
    return
  fi

  step "pinned downloads without PDFium (fetch.sh --no-pdfium)"
  ./fetch.sh --no-pdfium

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

  step "the app does not link PDFium (bound at run time for criterion 2 only)"
  local libs
  case $platform in
    macos) libs=$(otool -L "$bin") ;;
    *) libs=$(ldd "$bin") ;;
  esac || die "cannot list the libraries $bin links"
  echo "$libs" | sed 's/^/  /'
  if grep -qi pdfium <<<"$libs"; then die "$bin links PDFium"; fi
  echo "no PDFium among $(wc -l <<<"$libs") libraries"

  step "self-test of criteria 1, 3, 4, without PDFium"
  local st=0
  IDRIS_SPIKE_MODE=selftest IDRIS_SPIKE_OUT=$json \
    run_with_timeout "$SELFTEST_TIMEOUT" env -u IDRIS_SPIKE_PDFIUM "$bin" || st=$?
  echo "app exit status $st"
  [ -f "$json" ] || die "no self-test result $json"
  # The result counts only with all three suites present and ok.
  node -e '
    const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
    console.log(`webview ${r.env.webview}, Unicode ${r.env.unicode}, ${r.env.os}, PDFium ${r.env.pdfium}`);
    let ok = r.ok === true && r.env.pdfium === null;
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
platform=${1:?usage: run.sh <platform> [<rev> [selftest|bench]]}
rev=${2:-HEAD}
mode=${3:-selftest}
case $platform in
  linux | macos | windows) ;;
  android) die "android is not supported yet" ;;
  *) die "unknown platform $platform (linux, macos, windows)" ;;
esac
case $mode in
  selftest) suffix= ;;
  bench) suffix=-bench; [ "$platform" = linux ] || die "bench runs on linux only so far" ;;
  *) die "unknown mode $mode (selftest, bench)" ;;
esac
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
sub=${here#"$root"/}
sha=$(git -C "$root" rev-parse --verify "$rev^{commit}")
cache=${IDRIS_SPIKE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/idris-spike-p0}
mkdir -p "$here/out" "$cache"
log=$here/out/$platform-$sha$suffix.log
json=$here/out/$platform-$sha$suffix.json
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
[ "$mode" = selftest ] || grep -q '^bench_steps()' "$copy/$sub/run.sh" || die "no bench in run.sh at $sha"

start=$(date +%s)
set +e
CARGO_TARGET_DIR=$cache/target IDRIS_SPIKE_DOWNLOADS=$cache/downloads \
  IDRIS_SPIKE_DATA_CACHE=$cache/data \
  bash "$copy/$sub/run.sh" --steps "$platform" "$json" "$mode" 2>&1 | tee "$log"
st=${PIPESTATUS[0]}
set -e
secs=$(($(date +%s) - start))
if [ "$st" = 0 ]; then verdict=PASS; else verdict="FAIL (exit $st)"; fi
echo "Finished in ${secs}s" | tee -a "$log"
echo "$platform $sha $mode: $verdict" | tee -a "$log"
echo "Log: $log"
[ -f "$json" ] && echo "Result: $json"
exit "$st"

#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# All local checks of a subtask with code (README, "Проверки").
#
# Usage (from anywhere): tools/check.sh
#   For each check: its name, exit code and time; for a failed one also the end
#   of its output. The full output is in a file outside the repository. Goes on
#   after a failure; the exit code is 1 if any check failed.
set -u
cd "$(dirname "$0")/.." || exit 1
export CARGO_TERM_COLOR=never NO_COLOR=1
logs=$(mktemp -d "${TMPDIR:-/tmp}/idris-check.XXXXXX") || exit 1
failed=0

# On the pinned Node, as in CI; when PATH has another one, fnm finds it by .node-version.
interface() (
  cd apps/client || exit
  run=()
  [ "$(node --version)" = "v$(cat .node-version)" ] || run=(fnm exec)
  "${run[@]}" npm ci --no-audit --no-fund && "${run[@]}" npm run build:ui && "${run[@]}" npm run test:ui
)
# The tests of the pdf process need PDFium.
tests() { tools/fetch-pdfium.sh && cargo test --workspace --locked; }

# The tests may use `unwrap`, the code of the product may not: the second run is without them.
lints() {
  cargo clippy --workspace --all-targets --locked -- -D warnings &&
    cargo clippy --workspace --locked -- -D warnings -D clippy::unwrap_used
}

# start NAME COMMAND...: run in the background, output and result in files.
start() {
  local name=$1 begin=$SECONDS
  shift
  { "$@" > "$logs/$name.log" 2>&1 < /dev/null; echo "$? $((SECONDS - begin))" > "$logs/$name.result"; } &
}

# report NAME...: wait for everything started, then print these checks in order.
report() {
  local name code time
  wait
  for name in "$@"; do
    # No result file: the check was killed.
    read -r code time 2> /dev/null < "$logs/$name.result" || { code=killed time='?'; }
    printf '%-10s exit %s, %s s, %s\n' "$name" "$code" "$time" "$logs/$name.log"
    if [ "$code" != 0 ]; then
      failed=$((failed + 1))
      tail -n 40 "$logs/$name.log" | sed 's/^/    /'
    fi
  done
}

# Light checks that share nothing run together.
start docs python3 -I tools/check-docs.py
start workspace python3 -I tools/check-workspace.py  # dependency direction, crate licences, SPDX
start fmt cargo fmt --all --check -- --color never
start deny cargo deny --locked check licenses advisories bans sources
start interface interface
report docs workspace fmt deny interface

# After the interface: Tauri embeds ui/www into the client. One at a time: both
# build in target/ and need the memory.
start clippy lints
report clippy
start tests tests
report tests

if [ "$failed" != 0 ]; then
  echo "FAILED: $failed of 7"
  exit 1
fi
echo "ok: 7 of 7"

#!/usr/bin/env bash
# W13: translate admit_q of evidence-core to Rocq with Charon and Aeneas, twice, each time
# from a clean copy, and store the output unedited in gen/. ../regenerate.sh of W12 for
# another slice and another starting point; the mutants are added in step 13.6.
# Usage: refinement/admitq/regenerate.sh [--check]
#   --check compares a new translation with gen/ and writes nothing there.
# Fails when a tool, an input or the result differs: another version, another blob, a nonzero
# exit code or a new warning of Aeneas, a translation with --release that is not the same bytes.
# Needs charon and aeneas in PATH in the pinned versions, git, nix-store. That gen/ compiles is
# checked by build.sh.
set -euo pipefail
export LC_ALL=C

slice=d015723cf9fbbf006536469847f5191b4e285b3a
blobs='60c31e0e5230024e2e908661c2430c7e56455cd6 crates/evidence-core/src/admit.rs
a2f37ee756365120ba22476c386a8d9c682f2fd1 crates/evidence-core/src/boundary.rs
5c9d3ef2e8f1ef4220ee4fe4388a23b2bc8c345a crates/evidence-core/src/page.rs
b9e56ac2f88265c2c308f773a76e2500fe64e563 crates/evidence-core/src/policy.rs
89db609fd4bc7ed313b83179f7fe9a2158b88909 crates/evidence-core/src/span.rs
d39db247698ddbe9648dd053f978178302a500c6 crates/evidence-core/src/manifest.rs
3eedf3c0fc68aeab9be05e8fc47ec7326641b1b0 crates/evidence-core/src/lib.rs
46d22cb398a770d7215edb853e9fae5dbdb171eb crates/core/src/lib.rs
dc8416293f244e06adb323467ddb56916ea7330b Cargo.lock
41b4af64735ef9efe201e6985127a92e0297735a rust-toolchain.toml'
# The tools and their options are those of W12.
charon_hash=sha256:06b0piwz8v786miqlx6njda1bs244drmccdp9rwb4816qcmdlx7k
aeneas_hash=sha256:1wrij9pmjwq31dzqb1c0s8aiv6zpdv1fz1iaqckxsr1w36jhvc1w
target=x86_64-unknown-linux-gnu
starts=(--start-from=crate::admit::admit_q)
includes=(--include=idris_core --include=core::bool::_ --include=core::option::_
  --include=core::convert::num::_ --include=core::num::error::_)
flags=(-backend coq -split-files -loops-to-rec -use-fuel)

case "${1:-}" in
  '') check=0 ;;
  --check) check=1 ;;
  *) echo "usage: regenerate.sh [--check]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
gen=$here/gen

store_hash() { nix-store -q --hash "$(readlink -f "$(command -v "$1")" | cut -d/ -f1-4)"; }
[ "$(store_hash charon)" = "$charon_hash" ] || { echo "charon is not the pinned build" >&2; exit 1; }
[ "$(store_hash aeneas)" = "$aeneas_hash" ] || { echo "aeneas is not the pinned build" >&2; exit 1; }
while read -r blob path; do
  [ "$(git -C "$root" rev-parse "$slice:$path")" = "$blob" ] || { echo "blob of $path differs" >&2; exit 1; }
done <<<"$blobs"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# run LOG COMMAND...: quiet unless the command fails.
run() {
  local log=$1
  shift
  timeout 600 "$@" >"$log" 2>&1 || { echo "failed: $1, $log" >&2; cat "$log" >&2; return 1; }
}

# tools DIR VARIANT [CARGO OPTION]: Charon and Aeneas on DIR/src, the output into DIR/VARIANT.
tools() {
  local d=$1 v=$2
  shift 2
  mkdir -p "$d/llbc/$v"
  (cd "$d/src/crates/evidence-core" &&
    CARGO_TARGET_DIR=$d/target run "$d/charon-$v.log" charon cargo --preset=aeneas \
      "${starts[@]}" "${includes[@]}" --dest-file "$d/llbc/$v/idris_evidence_core.llbc" -- \
      -p idris-evidence-core --locked --offline --target "$target" "$@")
  run "$d/aeneas-$v.log" aeneas "${flags[@]}" -no-progress-bar -print-error-emitters \
    -dest "$d/$v" "$d/llbc/$v/idris_evidence_core.llbc"
  # The one warning expected: this build of Aeneas has no Primitives.v to copy; lib/ has it.
  ! grep 'Warn\|Error' "$d/aeneas-$v.log" | grep -v 'Could not copy the primitives file' >&2 ||
    { echo "Aeneas warns, $d/aeneas-$v.log" >&2; return 1; }
}

# translate DIR: from a clean copy into DIR/out, with the dev and the release profile.
translate() {
  local d=$1
  mkdir -p "$d/src"
  git -C "$root" archive "$slice" | tar -x -C "$d/src"
  tools "$d" dev
  tools "$d" release --release
  diff -r "$d/dev" "$d/release" >&2 || { echo "the release profile translates differently" >&2; return 1; }
  cp -r "$d/dev" "$d/out"
  {
    echo "slice $slice"
    echo "$blobs"
    echo "charon $(charon version) $charon_hash"
    aeneas -version
    echo "aeneas $aeneas_hash"
    echo "charon options: --preset=aeneas ${starts[*]} ${includes[*]}"
    echo "cargo options: -p idris-evidence-core --locked --offline --target $target; the same with --release"
    echo "aeneas options: ${flags[*]}"
    echo "sha256:"
    (cd "$d" && find llbc -name '*.llbc' | sort | xargs sha256sum)
    (cd "$d/out" && find . -type f ! -name MANIFEST.txt | sort | xargs sha256sum)
  } >"$d/out/MANIFEST.txt"
}

translate "$tmp/one" & a=$!
translate "$tmp/second-copy" & b=$!
wait "$a"
wait "$b"
diff -r "$tmp/one/out" "$tmp/second-copy/out" || { echo "Two translations differ" >&2; exit 1; }
echo "Two translations from clean copies are equal, --release changes nothing"

if [ "$check" = 1 ]; then
  diff -r "$tmp/one/out" "$gen" || { echo "gen/ differs from the translation" >&2; exit 1; }
  echo "gen/ equals the translation"
else
  rm -rf "$gen"
  cp -r "$tmp/one/out" "$gen"
  echo "gen/ written"
fi

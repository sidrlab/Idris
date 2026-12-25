#!/usr/bin/env bash
# Step 12.1a of W12: translate the slice of evidence-core with Charon and Aeneas for Rocq
# and Lean, twice, each time from a clean copy, and store the output unedited in scout/.
# Usage: refinement/regenerate.sh [--check]
#   --check compares a new translation with scout/ and writes nothing there.
# Aeneas fails on `lookup` (see SCOUT.md), so its exit codes and errors are recorded in
# scout/RESULTS.txt and compared like the rest: a changed result is a difference too.
# Needs charon and aeneas in PATH in the pinned versions, git, nix-store, patch.
set -euo pipefail
export LC_ALL=C

slice=cb266c864b383a95d73e20feeecb16d7065bda42
blobs='b5ea7409a561421cd7ebb0998223afdcd5776cdd crates/evidence-core/src/lib.rs
657762d7cb33b97a5636ab44744184ce9d3b3d81 crates/evidence-core/src/manifest.rs
2c21c8ec02365314e6242c85c85e17848e6675ff crates/evidence-core/src/span.rs
7e0623fa04604b798f73a2f4972222ce14eda4e3 crates/core/src/lib.rs
dc8416293f244e06adb323467ddb56916ea7330b Cargo.lock
41b4af64735ef9efe201e6985127a92e0297735a rust-toolchain.toml'
charon_hash=sha256:06b0piwz8v786miqlx6njda1bs244drmccdp9rwb4816qcmdlx7k
aeneas_hash=sha256:1wrij9pmjwq31dzqb1c0s8aiv6zpdv1fz1iaqckxsr1w36jhvc1w

starts=(--start-from=crate::manifest::lookup --start-from=crate::span::quote_end
  --start-from=crate::span::slice)
# Bodies of std that the assignment wants translated. core::num::error is needed only for
# 32 bits, where try_from builds the error; it is included for both widths alike.
includes=(--include=idris_core --include=core::bool::_ --include=core::option::_
  --include=core::convert::num::_ --include=core::num::error::_)
coq_flags=(-backend coq -split-files -loops-to-rec -use-fuel)
lean_flags=(-backend lean -split-files)

case "${1:-}" in
  '') check=0 ;;
  --check) check=1 ;;
  *) echo "usage: regenerate.sh [--check]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
out=$here/scout

store_hash() { nix-store -q --hash "$(readlink -f "$(command -v "$1")" | cut -d/ -f1-4)"; }
[ "$(store_hash charon)" = "$charon_hash" ] || { echo "charon is not the pinned build" >&2; exit 1; }
[ "$(store_hash aeneas)" = "$aeneas_hash" ] || { echo "aeneas is not the pinned build" >&2; exit 1; }
while read -r blob path; do
  [ "$(git -C "$root" rev-parse "$slice:$path")" = "$blob" ] || { echo "blob of $path differs" >&2; exit 1; }
done <<<"$blobs"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Error blocks of an Aeneas log, without colours, traces and temporary paths.
errors() {
  sed -E 's/\x1b\[[0-9;]*m//g' "$1" |
    awk '/^\[Error\]|^Fatal error/ {on=1} /^\[(Info|Warn)|^$|^(Raised|Called|Re-raised) / {on=0} on {print "    " $0}' |
    cut -c1-240
}

# aeneas_both NAME LLBC DEST RESULTS: both backends on one .llbc.
aeneas_both() {
  local name=$1 llbc=$2 dest=$3 results=$4 b code
  local flags
  for b in coq lean; do
    case $b in coq) flags=("${coq_flags[@]}") ;; lean) flags=("${lean_flags[@]}") ;; esac
    code=0
    timeout 600 aeneas "${flags[@]}" -no-progress-bar -print-error-emitters \
      -dest "$dest/$b" "$llbc" >"$dest.log" 2>&1 || code=$?
    echo "$name, $b: aeneas exit $code" >>"$results"
    errors "$dest.log" >>"$results"
  done
}

# translate DIR: everything from a clean copy into DIR.
translate() {
  local d=$1 v src target extra f
  mkdir -p "$d/src" "$d/out/examples" "$d/llbc"
  git -C "$root" archive "$slice" | tar -x -C "$d/src"
  : >"$d/out/RESULTS.txt"
  # The last variant is not the slice: variant.patch avoids both gaps, for the owner to decide.
  cp -r "$d/src" "$d/src-variant"
  patch -s -d "$d/src-variant" -p1 <"$out/examples/variant.patch"
  for v in x86_64 i686 release variant; do
    src=$d/src target=x86_64-unknown-linux-gnu extra=()
    case $v in i686) target=i686-unknown-linux-gnu ;; release) extra=(--release) ;;
      variant) src=$d/src-variant ;; esac
    mkdir -p "$d/llbc/$v" "$d/$v"
    (cd "$src/crates/evidence-core" &&
      CARGO_TARGET_DIR=$d/target timeout 600 charon cargo --preset=aeneas "${starts[@]}" \
        "${includes[@]}" --dest-file "$d/llbc/$v/idris_evidence_core.llbc" -- \
        -p idris-evidence-core --locked --offline --target "$target" "${extra[@]}") \
      >"$d/charon.log" 2>&1 || { cat "$d/charon.log" >&2; exit 1; }
    aeneas_both "$v" "$d/llbc/$v/idris_evidence_core.llbc" "$d/$v" "$d/out/RESULTS.txt"
  done
  cp -r "$d/x86_64/coq" "$d/x86_64/lean" "$d/out/"
  for v in i686 release; do
    (cd "$d" && diff -r -U2 --label x86_64 --label "$v" x86_64 "$v") >"$d/out/$v.diff" || true
  done

  cp "$out"/examples/*.rs "$out"/examples/*.patch "$d/out/examples/"
  cp -r "$d/variant" "$d/out/examples/variant"
  for f in gap_find gap_ok f_for f_while_next f_get f_position f_split; do
    case $f in gap_*) v=gaps ;; *) v=forms ;; esac
    (cd "$d/out/examples" && timeout 600 charon rustc --preset=aeneas --start-from="crate::$f" \
      --include=core::option::_ --include=core::result::_ --dest-file "$d/llbc/$f.llbc" -- \
      "$v.rs" --crate-name="$v" --crate-type=rlib --edition=2024 --emit=metadata \
      --out-dir "$d/target") >"$d/charon.log" 2>&1 || { cat "$d/charon.log" >&2; exit 1; }
    aeneas_both "examples/$v.rs $f" "$d/llbc/$f.llbc" "$d/ex-$f" "$d/out/RESULTS.txt"
  done

  {
    echo "slice $slice"
    echo "$blobs"
    echo "charon $(charon version) $charon_hash"
    aeneas -version
    echo "aeneas $aeneas_hash"
    echo "charon options: --preset=aeneas ${starts[*]} ${includes[*]}"
    echo "aeneas options: ${coq_flags[*]}; ${lean_flags[*]}"
    echo "sha256:"
    (cd "$d" && find llbc -name '*.llbc' | sort | xargs sha256sum)
    (cd "$d/out" && find . -type f ! -name MANIFEST.txt | sort | xargs sha256sum)
  } >"$d/out/MANIFEST.txt"
}

translate "$tmp/one" &
translate "$tmp/second-copy" &
wait -n
wait -n
diff -r "$tmp/one/out" "$tmp/second-copy/out" || { echo "Two translations differ" >&2; exit 1; }
echo "Two translations from clean copies are equal"

if [ "$check" = 1 ]; then
  diff -r "$tmp/one/out" "$out" || { echo "scout/ differs from the translation" >&2; exit 1; }
  echo "scout/ equals the translation"
else
  rm -rf "$out"
  cp -r "$tmp/one/out" "$out"
  echo "scout/ written"
fi

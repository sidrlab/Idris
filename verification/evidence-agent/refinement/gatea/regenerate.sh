#!/usr/bin/env bash
# W15: translate gate_a of evidence-core to Rocq with Charon and Aeneas, twice, each time
# from a clean copy, and store the output unedited in gen/. Then translate each mutant,
# mutants/*/mutant.patch applied to a clean copy, into mutants/*/gen.
# ../admitq/regenerate.sh of W14 for another slice and another starting point.
# Usage: refinement/gatea/regenerate.sh [--check]
#   --check compares a new translation with gen/ and mutants/ and writes nothing there.
# Fails when a tool, an input or the result differs: another version, another blob, a nonzero
# exit code or a new warning of Aeneas, a translation with --release that is not the same bytes.
# Needs charon and aeneas in PATH in the pinned versions, git, nix-store. That gen/ compiles is
# checked by build.sh, that the mutants are rejected by reviews/w15/reproduce.sh.
set -euo pipefail
export LC_ALL=C

slice=4c6f22fe73045df8210a9206c663e2e4e851d9f8
blobs='6dce44218993fe4b9aa1fae7ae84a30a8eb513c1 crates/evidence-core/src/gate.rs
bcb454d9cb9e7c6918261138548e2223026a83f7 crates/evidence-core/src/snapshot.rs
1c5ed7064f7fba3765c6027372a7ca100e5eae7d crates/evidence-core/src/admit.rs
025741e3e488b1692e4d82211aeec2f17d009a81 crates/evidence-core/src/boundary.rs
13e3b5c37f2c40d3ead27e3c1ac932e1f4d255ea crates/evidence-core/src/page.rs
b9e56ac2f88265c2c308f773a76e2500fe64e563 crates/evidence-core/src/policy.rs
89db609fd4bc7ed313b83179f7fe9a2158b88909 crates/evidence-core/src/span.rs
d39db247698ddbe9648dd053f978178302a500c6 crates/evidence-core/src/manifest.rs
1363fb105d17f574ed684a42ad119afcc8c2abf1 crates/evidence-core/src/lib.rs
e6bb32faff40dff784f841fa5240352d97928602 crates/core/src/lib.rs
dc8416293f244e06adb323467ddb56916ea7330b Cargo.lock
41b4af64735ef9efe201e6985127a92e0297735a rust-toolchain.toml'
# The tools and their options are those of W12.
charon_hash=sha256:06b0piwz8v786miqlx6njda1bs244drmccdp9rwb4816qcmdlx7k
aeneas_hash=sha256:1wrij9pmjwq31dzqb1c0s8aiv6zpdv1fz1iaqckxsr1w36jhvc1w
target=x86_64-unknown-linux-gnu
starts=(--start-from=crate::gate::gate_a)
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
mutants=$here/mutants

store_hash() { nix-store -q --hash "$(readlink -f "$(command -v "$1")" | cut -d/ -f1-4)"; }
[ "$(store_hash charon)" = "$charon_hash" ] || { echo "charon is not the pinned build" >&2; exit 1; }
[ "$(store_hash aeneas)" = "$aeneas_hash" ] || { echo "aeneas is not the pinned build" >&2; exit 1; }
while read -r blob path; do
  [ "$(git -C "$root" rev-parse "$slice:$path")" = "$blob" ] || { echo "blob of $path differs" >&2; exit 1; }
done <<<"$blobs"

tmp=$(mktemp -d)
# After a failure too: nothing started below outlives the script.
trap 'wait; rm -rf "$tmp"' EXIT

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

copy() { mkdir -p "$1/src" && git -C "$root" archive "$slice" | tar -x -C "$1/src"; }

# translate DIR: from a clean copy into DIR/out, with the dev and the release profile.
translate() {
  local d=$1
  copy "$d"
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

# mutant NAME: the dev profile, once.
mutant() {
  local d=$tmp/mutant-$1
  copy "$d"
  patch -s -p1 --no-backup-if-mismatch -d "$d/src" <"$mutants/$1/mutant.patch"
  tools "$d" dev
}

# At most $jobs translations at a time: Aeneas takes about 400 MB for each.
jobs=4
start() {
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do sleep 0.2; done
  "$@" &
}

start translate "$tmp/one"; a=$!
start translate "$tmp/second-copy"; b=$!
names=() pids=()
for f in "$mutants"/*/mutant.patch; do
  f=${f%/mutant.patch}
  names+=("${f##*/}")
  start mutant "${f##*/}"; pids+=($!)
done
wait "$a"
wait "$b"
diff -r "$tmp/one/out" "$tmp/second-copy/out" || { echo "Two translations differ" >&2; exit 1; }
echo "Two translations from clean copies are equal, --release changes nothing"

# Only the functions of a mutant may differ from gen/, not the types.
for i in "${!pids[@]}"; do
  wait "${pids[$i]}" || { echo "mutant ${names[$i]} failed" >&2; exit 1; }
  for f in Types TypesExternal_Template; do
    cmp "$tmp/mutant-${names[$i]}/dev/IdrisEvidenceCore_$f.v" "$tmp/one/out/IdrisEvidenceCore_$f.v" >&2
  done
done
{
  echo "slice $slice"
  echo "tools and options: as in ../gen/MANIFEST.txt, without --release"
  echo "sha256:"
  for n in "${names[@]}"; do
    (cd "$tmp/mutant-$n" && sha256sum llbc/dev/idris_evidence_core.llbc | sed "s,llbc/dev/idris_evidence_core,llbc/$n,")
    (cd "$mutants" && sha256sum "./$n/mutant.patch")
    (cd "$tmp/mutant-$n/dev" && sha256sum IdrisEvidenceCore_Funs.v | sed "s,  ,  ./$n/gen/,")
    (cd "$tmp/mutant-$n/dev" && sha256sum IdrisEvidenceCore_FunsExternal_Template.v | sed "s,  ,  not stored: $n/,")
  done
} >"$tmp/MANIFEST.txt"

if [ "$check" = 1 ]; then
  diff -r "$tmp/one/out" "$gen" || { echo "gen/ differs from the translation" >&2; exit 1; }
  echo "gen/ equals the translation"
  for n in "${names[@]}"; do
    diff "$tmp/mutant-$n/dev/IdrisEvidenceCore_Funs.v" "$mutants/$n/gen/IdrisEvidenceCore_Funs.v" ||
      { echo "mutants/$n/gen differs from the translation" >&2; exit 1; }
  done
  diff "$tmp/MANIFEST.txt" "$mutants/MANIFEST.txt" || { echo "mutants/MANIFEST.txt differs" >&2; exit 1; }
  echo "The ${#names[@]} mutants equal their translations"
else
  rm -rf "$gen"
  cp -r "$tmp/one/out" "$gen"
  for n in "${names[@]}"; do
    mkdir -p "$mutants/$n/gen"
    cp "$tmp/mutant-$n/dev/IdrisEvidenceCore_Funs.v" "$mutants/$n/gen/"
  done
  cp "$tmp/MANIFEST.txt" "$mutants/MANIFEST.txt"
  echo "gen/ and the ${#names[@]} mutants written"
fi

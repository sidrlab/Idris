#!/usr/bin/env bash
# Exercise the package workflow with synthetic histories. No remote and no proof claims.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset GIT_DIR GIT_COMMON_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES
export TMPDIR=$tmp GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=
ea=verification/evidence-agent
tools=$ea/tools
src=$ea/rocq
e0b=research/evidence-agent/E0B.md
decision=docs/architecture-v0.2/DECISION.md
check=$tools/check-package.sh

save() { git add . && git commit -qm "$1"; }
reject() {
  local reason=$1
  shift
  if "$@" >"$tmp/out" 2>&1 || ! grep -Fq "$reason" "$tmp/out"; then
    cat "$tmp/out" >&2
    echo "Expected failure: $reason" >&2
    exit 1
  fi
}

# The text of E0b, its tag and the record of the owner, as in DECISION §63.
freeze() {
  mkdir -p "${decision%/*}"
  echo "${1:-E0b}" > "$e0b"
  save 'E0b text'
  git tag -f e0b-frozen >/dev/null
  echo "E0b: \`$(git rev-parse HEAD)\`, blob \`$(git rev-parse "HEAD:$e0b")\`, \`e0b-frozen\`" >> "$decision"
  save 'E0b freeze'
}

fixture() {
  git init -q -b formal/e0-complete "$tmp/$1"
  cd "$tmp/$1"
  git config user.name 'Synthetic test'
  git config user.email test@example.invalid
  git config maintenance.auto false   # it would run while the repository is copied
  mkdir -p "$tools" "$src" research/evidence-agent
  cp "$here"/{check-package,reproduce-at,lemma-index}.sh "$tools/"
  echo r4 > research/evidence-agent/A1_SPECIFICATION.md
  echo r5 > research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
  echo W8 > "$src/W8_STATUS.md"
  echo Base.v > "$src/_CoqProject"
  echo 'Lemma base : True.' > "$src/Base.v"
  save W8
  git tag e0a-a1-r5-frozen
  git tag e0a-w8-accepted
}

stage() {
  local n=$1 review=$ea/reviews/w$1-review dir=$ea/reviews/w$1 cand
  echo "W$n ${2:-}" > "$src/W${n}_STATUS.md"
  save "W$n base"
  git tag "e0a-w$n-base"
  mkdir -p "$dir"
  echo "Lemma sample$n : True." > "$src/Test$n.v"
  echo "Test$n.v" >> "$src/_CoqProject"
  printf 'test -f "$1/%s/Test%s.v"\n' "$src" "$n" > "$dir/reproduce.sh"
  save "W$n candidate"
  cand=$(git rev-parse HEAD)
  "$tools/reproduce-at.sh" --record "$n" >"$tmp/run"
  git tag "e0a-w$n-candidate"
  echo "$cand" >> "$src/W${n}_STATUS.md"
  echo 'Verdict: test' > "$review/FINDINGS.md"
  save "W$n report"
}

accept() {
  "$check" "$1" >"$tmp/package" || { cat "$tmp/package"; exit 1; }
  git tag "e0a-w$1-accepted" "e0a-w$1-candidate"
  echo "e0a-w$1-accepted" >> "$src/W${1}_STATUS.md"
  save "W$1 accepted"
}

fixture good
stage 10
reject 'base differs' "$check" 10 HEAD e0a-w8-accepted
accept 10
end10=$(git rev-parse HEAD)
stage 13 T4r
accept 13
stage 11
accept 11
# A separate synthetic history for changes between stages, before the next base.
cp -R "$tmp/good" "$tmp/broken"
cp -R "$tmp/good" "$tmp/unfrozen"
cp -R "$tmp/good" "$tmp/drifted"
freeze
cp -R "$tmp/good" "$tmp/refrozen"
cp -R "$tmp/good" "$tmp/other"
stage 9
reject 'missing or unrelated refs/tags/e0a-w9-accepted' "$check" --final
echo 'Revision 2' > "$ea/reviews/w9/notes.md"
save 'Second W9 candidate'
second=$(git rev-parse HEAD)
git tag e0a-w9-candidate-2
echo "$second" >> "$src/W9_STATUS.md"
save 'W9 updated report'
reject 'no local run' "$check" 9
"$tools/reproduce-at.sh" --record 9 "$second" >"$tmp/run"
save 'Record exact second candidate'
"$check" 9 >"$tmp/package"
git tag e0a-w9-accepted "$second"
echo 'e0a-w9-accepted' >> "$src/W9_STATUS.md"
save 'W9 accepted'
"$check" --final >"$tmp/final" || { cat "$tmp/final"; exit 1; }
grep -q 'frozen E0b unchanged' "$tmp/final"
"$check" 10 "$end10" >"$tmp/earlier"
"$tools/lemma-index.sh" >"$tmp/index"
grep -q $'^w13\tTest13.v:' "$tmp/index"
grep -q $'^w10\tTest10.v:' "$tmp/index"

echo 'repeat' > "$ea/reviews/w9-review/FINDINGS-2.md"
save 'Repeat review'
echo 'edited' >> "$ea/reviews/w9-review/FINDINGS-2.md"
save 'Edit review'
reject 'FINDINGS-2.md changed' "$check" 9
echo tampered >> "$src/Test9.v"
save 'Edit after candidate'
reject 'changed after the candidate' "$check" 9
echo tampered >> research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
save 'Edit frozen'
reject 'differs from e0a-a1-r5-frozen' "$check" 9
echo tampered >> "$e0b"
save 'Edit frozen E0b'
reject "$e0b differs from e0b-frozen" "$check" 9

# E0b without the freeze, with a text changed after it, with a tag that DECISION does not approve.
cd "$tmp/unfrozen"
stage 9
reject 'missing e0b-frozen' "$check" 9
freeze
reject 'e0b-frozen is not in the W9 base' "$check" 9
cd "$tmp/drifted"
freeze
echo 'after the freeze' >> "$e0b"
save 'Change E0b before W9 base'
stage 9
reject "$e0b differs from e0b-frozen" "$check" 9
cd "$tmp/refrozen"
echo 'not approved' >> "$e0b"
save 'Another E0b'
git tag -f e0b-frozen >/dev/null
stage 9
reject 'does not approve e0b-frozen' "$check" 9
# Any other stage that starts from the frozen E0b keeps it too.
cd "$tmp/other"
stage 15
"$check" 15 >"$tmp/package"
grep -q 'frozen E0b unchanged' "$tmp/package"
echo tampered >> "$e0b"
save 'Edit frozen E0b'
reject "$e0b differs from e0b-frozen" "$check" 15

# A stage about the code of the core, accepted by CI: W14, which was W13 at its base. Its files of
# refinement/ and the missing local run are allowed to it and to no stage without a row.
fixture core
echo 'the former number of W14' > "$src/W13_STATUS.md"
save 'Assignment'
cp -R "$tmp/core" "$tmp/ordinary"
core() {
  stage "$1"
  mkdir -p "$ea/refinement/admitq"
  echo 'Lemma refines : True.' > "$ea/refinement/admitq/Proofs.v"
  save 'Refinement'
  git tag "e0a-w$1-candidate-2"
  git rev-parse HEAD >> "$src/W$1_STATUS.md"
  save 'Second candidate'
}
core 14
git rm -q "$src/W13_STATUS.md"
git commit -qm 'The former status removed'
reject "changed after the candidate: $src/W13_STATUS.md" "$check" 14
git tag e0a-w14-candidate-3
git rev-parse HEAD >> "$src/W14_STATUS.md"
save 'Third candidate'
"$check" 14 >"$tmp/package" || { cat "$tmp/package"; exit 1; }
grep -q 'W14 was accepted by CI' "$tmp/package"
echo x > "$ea/refinement/Other.v"
save 'Outside of the directory of W14'
reject "unexpected change since base $(git rev-parse --short=7 e0a-w14-base): A $ea/refinement/Other.v" "$check" 14
cd "$tmp/ordinary"
core 15
reject 'no local run' "$check" 15
"$tools/reproduce-at.sh" --record 15 e0a-w15-candidate-2 >"$tmp/run"
save 'Record the second candidate'
reject "A $ea/refinement/admitq/Proofs.v" "$check" 15
reject 'W13 has no acceptance' "$check" 15

cd "$tmp/broken"
freeze
echo changed >> "$src/Test13.v"
save 'Change W13 before W9 base'
stage 9
reject 'accepted sources from e0a-w13-accepted changed' "$check" 9
git tag -d e0a-w11-accepted >/dev/null
reject 'W11 has no acceptance' "$check" 9
echo 'LOCAL PASS wrong' >> "$ea"/reviews/w9-review/LOCAL-*.log
save 'Wrong run'
reject 'wrong revision or incomplete local run' "$check" 9
echo 'exit 1' > "$ea/reviews/w9/reproduce.sh"
save 'Failed script'
reject 'Run failed' "$tools/reproduce-at.sh" --record 9
test ! -e "$ea/reviews/w9-review/LOCAL-$(git rev-parse HEAD).log"
git tag e0a-w9-candidate-2
reject 'does not name' "$check" 9
echo 'Local E0 package tests passed.'

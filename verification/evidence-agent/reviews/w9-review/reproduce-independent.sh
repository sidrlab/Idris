#!/usr/bin/env bash
# Independent W9 definitions review. Run from any checkout that contains the candidate commit and this folder:
#   reviews/w9-review/reproduce-independent.sh          build, tables, review modules
#   reviews/w9-review/reproduce-independent.sh check    the same, then rocq check of the whole closure
#   reviews/w9-review/reproduce-independent.sh altered  the same, then 27 altered definitions
# Candidate sources come from the fixed SHA, only the review files from this folder. All products are temporary.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=19cf40af8a5068e99b129312e231d2513cbd839e
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.3.1
flags=(-q -w -abstract-large-number -Q . Idris)
echo "Candidate $candidate; Rocq $(rocq c --print-version)"
six="ReviewSpec AdmissibleB CodecSpecB RegistrySpec ViewSpecB StatementsB"
seven="$six T5AdmissibleB"

# 0. Sources: the frozen text and what the stage has changed.
spec=research/evidence-agent/E0B.md
test "$(git -C "$root" rev-parse 'e0b-frozen^{commit}')" = e0d51d7b97c3b2da0000ebda0f1ddc638dbae1b8
for r in e0b-frozen "$candidate"; do test "$(git -C "$root" rev-parse "$r:$spec")" = 78ee32ee91daf0e69ffce3657e29854ee37c7d4d; done
a1=research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
test "$(git -C "$root" rev-parse "e0a-a1-r5-frozen:$a1")" = "$(git -C "$root" rev-parse "$candidate:$a1")"
test "$(git -C "$root" diff --name-only e0a-w11-accepted "$candidate" -- "$src" | grep '\.v$' | sort | xargs -n1 basename)" = \
  "$(printf '%s.v\n' $seven | sort)"
test -z "$(git -C "$root" diff --name-only --diff-filter=MD e0a-w11-accepted "$candidate" -- "$src" | grep '\.v$')"
git -C "$root" archive "$candidate" "$src" research/evidence-agent | tar -x -C "$work"
echo "Sources: E0B.md = blob of DECISION §63, A1-r5 = frozen, seven new modules, accepted modules untouched"

# 1. The closure of the first six modules has no algorithm, gate or theorem and compiles alone.
cd "$work/$src"
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis)([^A-Za-z0-9_]|$)' $(printf '%s.v ' $seven); then exit 1; fi
deps() { rocq dep -sort -Q . Idris "$@" | tr ' ' '\n' | sed 's#^\./##' | grep '\.v$'; }
iso=$(deps $(printf '%s.v ' $six))
if grep -E '(Alg|Refl)\.v$|^Gate|^Theorems' <<<"$iso"; then exit 1; fi
if deps T5AdmissibleB.v | grep -E '^Gate[AB]|^Theorems'; then exit 1; fi
defs=$(sed -E 's/^ +//' $(printf '%s.v ' $seven) | grep -cE '^(Definition|Fixpoint|Inductive|Record) ')
test "$defs" = 197
echo "Layer: 197 definitions, closure of six modules is $(wc -w <<<"$iso") modules without *Alg, *Refl, Gate*, Theorems*"

# 2. Everything the review needs, two jobs.
cp "$here"/IndependentW9*.v "$here/tables_b.py" .
python3 -B tables_b.py "$work/$spec" "$work/research/evidence-agent/CODEC.md" > TablesW9.v
all=$(deps T5AdmissibleB.v IndependentW9.v IndependentW9Unit.v IndependentW9Enc.v IndependentW9EncB.v TablesW9.v)
{ echo '-Q . Idris'; echo '-arg -w -arg -abstract-large-number'; tr ' ' '\n' <<<"$all"; } > _Review
rocq makefile -f _Review -o Makefile.review > /dev/null 2>&1
make -f Makefile.review -j2 > "$work/build.log" 2>&1 || { tail -30 "$work/build.log"; exit 1; }
# Accepted modules give known deprecation warnings, the modules of the stage and of the review none.
if grep -E "^File \"\./($(tr ' ' '|' <<<"$seven")|IndependentW9[A-Za-z]*|TablesW9)\.v\"" "$work/build.log"; then exit 1; fi
echo "Built $(wc -w <<<"$all") modules; $(tail -1 TablesW9.v)"
total=0
for m in IndependentW9 IndependentW9Unit IndependentW9Enc IndependentW9EncB; do
  n=$(grep -c '^Print Assumptions' $m.v); total=$((total + n))
  test "$n" = "$(grep -c '^Theorem ' $m.v)"
  rocq compile "${flags[@]}" $m.v > $m.log 2>&1
  test "$n" = "$(grep -c '^Closed under the global context$' $m.log)"
done
echo "Review modules: $total theorems, all closed under the global context"

# 3. The comparison of the tables rejects an altered table.
python3 -B - "$work/$spec" "$work/research/evidence-agent/CODEC.md" <<'PY'
import subprocess, sys, os
text = open(sys.argv[1], encoding='utf-8').read()
alt = [('tlang: u64, reviewer: u64', 'reviewer: u64, tlang: u64'), ('exp: u64, why: dig`', 'exp: u64, why: u64`'),
  ('core: EventCore, sig: Bytes', 'core: EventCore, sig: Text'), ('actor: u64, key: dig', 'key: dig, actor: u64'),
  ('mver: u64, gl: Option dig', 'mver: dig, gl: Option dig'), ('1 Reject, 2 Contested', '1 Contested, 2 Reject'),
  ('0 RowR(w: u64, rp: Report), 1 RowE(w: u64, η: Event)', '0 RowE(w: u64, η: Event), 1 RowR(w: u64, rp: Report)'),
  ('26 review_unavailable, 27 review_negative', '26 review_negative, 27 review_unavailable'),
  ('| `idris:e0b:review-note` | `Text`', '| `idris:e0b:review-note` | `Bytes`'),
  ('`u64 × Option (Option Registry)`', '`Registry`'),
  ('editors: list AuthEntry, rows: list Row', 'rows: list Row, editors: list AuthEntry')]
for i, (a, b) in enumerate(alt):
    assert text.count(a) >= 1, a
    open('E.md', 'w', encoding='utf-8').write(text.replace(a, b))
    open('Altered.v', 'w', encoding='utf-8').write(subprocess.run([sys.executable, '-B', 'tables_b.py', 'E.md', sys.argv[2]],
      capture_output=True, text=True, check=True).stdout)
    q = subprocess.run(['rocq', 'c', '-q', '-w', 'none', '-Q', '.', 'Idris', 'Altered.v'], capture_output=True, text=True)
    assert q.returncode == 1 and 'Error' in q.stderr, a
print('Tables: %d altered copies of E0B.md refused by Rocq' % len(alt))
PY

if [ "${1:-}" = check ]; then
  rocq check -silent -o -Q . Idris Idris.T5AdmissibleB Idris.TablesW9 Idris.IndependentW9EncB Idris.IndependentW9Enc > "$work/check.log" 2>&1
  tr '\n' ' ' < "$work/check.log" | grep -q 'Axioms: <none>'
  echo "rocq check: code 0, no axioms"
fi
if [ "${1:-}" = altered ]; then python3 -B "$here/altered.py" "$work/$src"; fi
echo "INDEPENDENT PASS $candidate"

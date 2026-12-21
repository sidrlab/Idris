#!/usr/bin/env bash
# Independent final W13 review (T4r). Run from any checkout that contains the
# candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w13-review/reproduce-independent-final.sh
# The candidate library and the committed IndependentW13.v are taken with git
# archive from the fixed SHA; only IndependentW13Final.v comes from this folder.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=a4e955085ec2432b1278e67ee8618a8813c93f1a
ea=verification/evidence-agent
src=$ea/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
git -C "$root" cat-file -e "$candidate^{commit}"
test "$(git -C "$root" rev-parse e0a-w13-candidate^{commit})" = "$candidate"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
echo "Candidate $candidate; $(rocq --version | head -1)"

git -C "$root" archive "$candidate" "$src" "$ea/reviews/w13-review/IndependentW13.v" | tar -x -C "$work"
cp "$work/$ea/reviews/w13-review/IndependentW13.v" "$here/IndependentW13Final.v" "$work/$src/"
cd "$work/$src"
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable|Context)([^A-Za-z0-9_]|$)' \
    IndependentW13Final.v; then
  exit 1
fi
for m in IndependentW13 IndependentW13Final; do
  rocq compile -q -Q . Idris "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  requests=$(grep -c '^Print Assumptions' "$m.v")
  closed=$(grep -c '^Closed under the global context$' "$m.log")
  test "$requests" = "$closed" || { cat "$m.log"; exit 1; }
  echo "$m: $closed/$requests closed"
done
rocq check -o -silent -Q . Idris Idris.IndependentW13Final Idris.IndependentW13 Idris.FirstFailure \
  > check.log 2>&1 || { cat check.log; exit 1; }
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log
done
echo "IndependentW13Final: rocq check -o PASS, no axioms ($(( $(date +%s) - began )) s)"

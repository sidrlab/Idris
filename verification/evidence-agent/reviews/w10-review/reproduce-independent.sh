#!/usr/bin/env bash
# Independent final review of W10 (T4c). Run from any checkout that contains
# the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w10-review/reproduce-independent.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW10.v comes from this folder. Nothing in the candidate changes:
# the probe copies of the F-001 outputs are new files in the temporary
# directory, built with the functions of the candidate's scenarios.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=75e9b268ef3c64e85f0b79964bd5cd0bfd21785b
ea=verification/evidence-agent
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
git -C "$root" cat-file -e "$candidate^{commit}"
test "$(git -C "$root" rev-parse e0a-w10-candidate^{commit})" = "$candidate"
git -C "$root" archive "$candidate" "$ea" | tar -x -C "$work"
cp "$here/IndependentW10.v" "$work/$ea/rocq/"
cd "$work/$ea/rocq"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
echo "Candidate $candidate; $(rocq --version | head -1)"

# 1. Candidate library (_CoqProject), W10 audit and its fingerprint.
rocq makefile -f _CoqProject -o Makefile.rocq > /dev/null
make -f Makefile.rocq -j"$(nproc)" > build.log 2>&1 || { tail -50 build.log; exit 1; }
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
rocq compile -q -Q . Idris AuditW10.v > AuditW10.log 2>&1 || { cat AuditW10.log; exit 1; }
test "$(grep -c '^Closed under the global context$' AuditW10.log)" = 44
test "$(grep -c '^Print Assumptions' AuditW10.v)" = 44
sed -e '/^Closed under the global context$/d' -e 's/[[:space:]]*$//' AuditW10.log |
  cmp - ../reviews/w10/STATEMENTS.txt
echo 'AuditW10: 44/44 closed; STATEMENTS.txt regenerated identically'

# 2. The review module.
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable|bypass_check)([^A-Za-z0-9_]|$)' \
    IndependentW10.v; then
  exit 1
fi
rocq compile -q -Q . Idris IndependentW10.v > IndependentW10.log 2>&1 || { cat IndependentW10.log; exit 1; }
test "$(grep -c '^Print Assumptions' IndependentW10.v)" = 9
test "$(grep -c '^Closed under the global context$' IndependentW10.log)" = 9
echo 'IndependentW10: 9/9 closed'
rocq check -o -silent -Q . Idris Idris.IndependentW10 Idris.AuditW10 Idris.OmissionsW10 \
  Idris.ExamplesW10 Idris.GateAComplete > check.log 2>&1 || { cat check.log; exit 1; }
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log
done
echo 'rocq check -o IndependentW10 and the W10 modules with their closure: no axioms'

# 3. Replay of the three F-001 probes with the functions of the scenarios.
w8=../reviews/w8/reproduce.sh
w10=../reviews/w10/reproduce.sh
sha1sum -- *.vo > pristine.sha1
{
  sed -n '/^declaration_range() {/,/^}/p' "$w8"
  sed -n '/^first_error_line() {/,/^}/p' "$w8"
  sed -n '/^expect_reject() {/,/^}/p' "$w8"
  sed -n '/^probe_output() {/,/^}/p' "$w10"
} > probe-functions.sh
# shellcheck source=/dev/null
source probe-functions.sh
probe_output unit invalid_unit
probe_output Q missing_entry
probe_output T missing_record
sha1sum --quiet -c pristine.sha1
echo "W10 INDEPENDENT PASS in $(( $(date +%s) - began ))s"

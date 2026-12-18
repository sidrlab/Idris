#!/usr/bin/env bash
# Run with verification/evidence-agent/tools/reproduce-at.sh <SHA> <script>.
set -euo pipefail
root=$(cd "${1:?expected the root of a clean checkout}" && pwd)
review=$root/research/evidence-agent/a1-r5-review
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
if command -v opam >/dev/null; then
    opam list --installed --short --columns=name,version rocq-stdlib
fi
cd "$work"
cp "$root"/verification/evidence-agent/rocq/{_CoqProject,*.v} .
# W8 @ 34f4b7dce0afd70b010084e6d8554bf779b226ad, including _CoqProject.
fingerprint=$(LC_ALL=C; export LC_ALL; sha256sum _CoqProject *.v | sha256sum)
if [[ ${fingerprint%% *} != 27dfdb7002f89f5b363212f080ba2803d5c94d33ec230afcc086163ad28481c5 ]]; then
    echo "Unexpected Rocq sources or project file" >&2
    exit 1
fi

# Check the named results again in a separate file. F-021 has no inline
# Print commands, and two modules define a result named history_scope.
files=()
expected=0
while read -r path names; do
    cp "$review/$path.v" .
    module=${path##*/}
    files+=("$module.v")
    echo "From Idris Require $module." >> ReviewAudit.v
    for name in $names; do
        echo "Print Assumptions $module.$name." >> ReviewAudit.v
        expected=$((expected + 1))
    done
done <<'RESULTS'
reviews/R2-rocq/ScopeR2 history_scope issued_translation admissible_refusal same_projection_different_view
counterexamples/F-001/CheckF001 pair_ready translation_witness lost_basis quote_witness quote_omitted unit_omitted
counterexamples/F-002/CheckF002 G2_G3 unit_codes QS2_QS5 quote_codes TS2 translation_codes sx_fixed
counterexamples/F-003/CheckF003 multiplicities full_outputs same_views different_counts controls
counterexamples/F-004/CheckF004 history_scope same_address_decide different_address
counterexamples/F-007/F007 f007
counterexamples/F-020/CheckF020 a_reference a_invisible_released a_rejected a_blank_admissible b_released b_rejected b_blank_admissible
counterexamples/F-021/CheckF021 a_at_9 a_at_10 a_v1_accepts_stale a_view_keeps_wb b_at_9 b_at_10 b_v1_whole_freshness b_fresh_runs_admit c_denied_then_admitted d_control refusal_horizon
counterexamples/F-022/CheckF022 coordinates internal_checks quote_cases conflicts translation_cases
RESULTS

rocq makefile -f _CoqProject "${files[@]}" -o Makefile
make -j"${JOBS:-2}" "${files[@]/%.v/.vo}"
cat ReviewAudit.v
rocq compile -Q . Idris ReviewAudit.v | tee assumptions.log
test "$(grep -Fxc 'Closed under the global context' assumptions.log)" = "$expected"
echo "$expected closed results in ${#files[@]} modules"
rocq check -Q . Idris Idris.ReviewAudit

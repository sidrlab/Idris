#!/usr/bin/env bash
# W0–W13 on Rocq 9.3.1 (DECISION §58): the accepted cumulative scenario of W13
# with the changes 9.3.1 needs, applied in memory. Run on an exact revision:
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/rocq-9.3.1/reproduce.sh
# On 9.1.1 the accepted scenario itself is run at e0a-w13-accepted.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
ea=verification/evidence-agent
port=$root/$ea/reviews/rocq-9.3.1
accepted13=a4e955085ec2432b1278e67ee8618a8813c93f1a
start931=ba96a902d84befad7dcc0730d18b05a0b9d31d10   # DECISION §58
# shellcheck source=port.sh
source "$port/port.sh"
git -C "$root" log -1 --format='Rocq 9.3.1 checkout %H %s'
git -C "$root" merge-base --is-ancestor "$accepted13" "$start931"
git -C "$root" merge-base --is-ancestor "$start931" HEAD
prior13=$root/$ea/reviews/w13/reproduce.sh
test "$(git hash-object --no-filters "$prior13")" = 9b4cf656c33cf9f879068a90da843d54581c5cf7

# 9.3 omits the parentheses around a final exists and prints "if x then" on a
# type other than bool as "if x is left _ then". The sources are compared byte
# for byte, so the saved 9.1.1 statements are compared up to these two and
# line breaks.
same_statements() {
  diff -u <(plain "$1") <(plain "$2")
}
plain() { tr -s '[:space:]' ' ' < "$1" | sed 's/ is left _ / /g' | tr -d '()' | tr ' ' '\n'; }

# Recorded local runs contain the output of Rocq with trailing spaces. They
# are excluded from the whitespace checks and compared as blobs instead.
logs='":(exclude)$ea/reviews/*/LOCAL-*.log"'
w10_log='":(exclude)$ea/reviews/w10-review/LOCAL-$accepted10.log"'
port8() {   # the W8 text, extended by W10 and W13
  replace cumulative "$port_version 9.1.1" "$port_version 9.3.1"
  replace cumulative "$w10_log" "$logs"
  replace cumulative 'check_blobs "$definitions13" "^$reviews/w13-review/" 4' \
    'check_blobs "$definitions13" "^$reviews/w13-review/" 4
check_blobs "$accepted13" "[.]v$" 112
check_blobs "$start931" "^$reviews/" 109'
  replace cumulative 'cp "$root/$w8/Statements.v" "$work/"' \
    'cp "$root/$w8/Statements.v" "$work/"
port_IndependentW5'
  # The regression of the final W13 review (W13-R-03).
  replace cumulative 'w13/LinkW13:12' 'w13/LinkW13:12 w13-review/IndependentW13Final:7'
  replace cumulative 'cmp statements.txt "$root/$w8/STATEMENTS.txt"' \
    'same_statements "$root/$w8/STATEMENTS.txt" statements.txt'
  replace cumulative 'lines, identical to the saved file"' 'lines, as saved on 9.1.1 up to printing"'
  # Since 9.2 the generated Id_rec repeats the match instead of calling Id_rect,
  # so exactly this name of section 1.11 is no longer referenced. Both forms
  # are convertible.
  replace cumulative 'test ! -s unreferenced.names ||' \
    'cat > IdRec931.v <<"IDREC"
From Idris Require Types.
Check (eq_refl : Types.Id_rec = fun tag (P : Types.Id tag -> Set) => Types.Id_rect tag P).
IDREC
rocq compile -q -Q . Idris IdRec931.v
test "$(cat unreferenced.names)" = Types.Id_rect ||'
}
port10() {   # the W10 text, extended by W13
  replace prior13 "$w10_log" "$logs"
  replace prior13 'cmp "$root/$w10/STATEMENTS.txt" w10.signatures' \
    'same_statements "$root/$w10/STATEMENTS.txt" w10.signatures'
}
scenario=$(cat "$prior13")
replace scenario 'diff --check "$start13" HEAD' "diff --check \"\$start13\" HEAD -- . $logs"
replace scenario 'cumulative=$(extend13 <<< "$cumulative")' 'cumulative=$(extend13 <<< "$cumulative"); port8'
replace scenario 'source /dev/stdin <<< "$prior13"' 'port10; source /dev/stdin <<< "$prior13"'
replace scenario 'diff -u "$root/$w13/STATEMENTS.txt" w13.signatures' \
  'same_statements "$root/$w13/STATEMENTS.txt" w13.signatures'
# shellcheck source=/dev/null
source /dev/stdin <<< "$scenario"
test "${expected_closed[IndependentW13Final]}" = 7
echo "ROCQ 9.3.1 MACHINE PASS in $(( $(date +%s) - began ))s (W0–W13, machine criteria only)"

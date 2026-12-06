#!/usr/bin/env bash
# Independent final review of W8 (cumulative audit of E0a). Run from any
# checkout that contains the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w8-review/reproduce-independent.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW8.v comes from this folder. Nothing in the candidate changes: the
# generated mutant modules are new files in the temporary directory, built with
# the strings and the awk replacement of the candidate's reviews/w8/reproduce.sh.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=f73e2fcea145ef8653d58429d497235c21b729ef
ea=verification/evidence-agent
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
git -C "$root" cat-file -e "$candidate^{commit}"
git -C "$root" archive "$candidate" "$ea" | tar -x -C "$work"
script=$work/$ea/reviews/w8/reproduce.sh
cp "$here/IndependentW8.v" "$work/$ea/rocq/"
cd "$work/$ea/rocq"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
echo "Candidate $candidate; $(rocq --version | head -1)"

# 1. Candidate library (_CoqProject).
rocq makefile -f _CoqProject -o Makefile.rocq > /dev/null
make -f Makefile.rocq -j"$(nproc)" > build.log 2>&1 || { tail -50 build.log; exit 1; }
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"

# 2. Generated mutant modules of the candidate scenario, then LinkW8.
generate() {
  local source=$1 out=$2 old=$3 new=$4
  grep -qF -- "$old" "$script"; grep -qF -- "$new" "$script"
  test "$(grep -cF -- "$old" "$source.v")" = 1
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$source.v" > "$out.v"
  test "$(diff "$source.v" "$out.v" | grep -c '^<')" = 1
  rocq compile -q -Q . Idris "$out.v"
  echo "Generated and compiled $out"
}
q='| PlannedQ id d => mkItem id KQ d'
generate GateA GateAW8O "$q" '| PlannedQ id d => mkItem id KQ (if existsb (fun r => match rec_resp r with [] => false | _ => true end) (env_o e) then DW permission_denied else d)'
generate GateA GateAW8P "$q" '| PlannedQ id d => mkItem id KQ (match payload with [] => d | _ => DW malformed_payload end)'
generate GateA GateAW8N "$q" '| PlannedQ id d => mkItem id KQ (match qs with (_, DW w) :: _ => DW w | _ => d end)'
generate GateA GateAW8H "$q" '| PlannedQ id d => mkItem id KQ (match env_h e with [] => d | _ => DW permission_denied end)'
generate HiQSpec HiQSpecW8K '| mkItem pid (KT qr) _ => mkHiItem pid (KT qr) None' '| mkItem pid (KT qr) d => mkHiItem pid (KT qr) (Some d)'
generate ViewSpec ViewSpecW8T '(map b (filter (refers_to (item_pid i)) items))' \
  '(map b (filter (fun j => refers_to (item_pid i) j && match item_dec j with DT _ => true | _ => false end) items))'
generate ViewSpec ViewSpecW8M '| KT qr => if id_eq_dec qr p then true else false' '| KT qr => if id_eq_dec qr p then false else true'
generate ViewSpec ViewSpecW8R '(filter is_head items))' '(rev (filter is_head items)))'
for f in w5-review/IndependentW5Final w6-review/IndependentW6Final w8/LinkW8; do
  cp "../reviews/$f.v" .; m=${f##*/}
  rocq compile -q -Q . Idris "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
test "$(grep -c '^Closed under the global context$' LinkW8.log)" = 19
echo 'LinkW8: 19/19 closed'

# 3. The review module.
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable|bypass_check)([^A-Za-z0-9_]|$)' \
    IndependentW8.v; then
  exit 1
fi
rocq compile -q -Q . Idris IndependentW8.v > IndependentW8.log 2>&1 || { cat IndependentW8.log; exit 1; }
test "$(grep -c '^Print Assumptions' IndependentW8.v)" = 9
test "$(grep -c '^Closed under the global context$' IndependentW8.log)" = 9
echo 'IndependentW8: 9/9 closed'
rocq check -o -silent -Q . Idris Idris.IndependentW8 Idris.LinkW8 > check.log 2>&1 || { cat check.log; exit 1; }
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log
done
echo 'rocq check -o IndependentW8, LinkW8 and their closure: no axioms'

# 4. STATEMENTS.txt regenerated with the local Stdlib.
cp ../reviews/w8/Statements.v .
rocq compile -q -Q . Idris Statements.v > statements.raw 2> statements.err
test ! -s statements.err
sed 's/[[:space:]]*$//' statements.raw | cmp - ../reviews/w8/STATEMENTS.txt
echo "STATEMENTS.txt regenerated: $(wc -l < ../reviews/w8/STATEMENTS.txt) lines, identical"
echo "INDEPENDENT W8 REVIEW PASS in $(( $(date +%s) - began ))s"

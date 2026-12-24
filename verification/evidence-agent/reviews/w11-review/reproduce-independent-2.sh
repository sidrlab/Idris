#!/usr/bin/env bash
# Second independent W11 definitions review: the changed formulas C3_codec,
# C4_any, Obj_codec of CodecSpec.v.
# Run from any checkout that contains the candidate commit and this folder:
#   bash verification/evidence-agent/reviews/w11-review/reproduce-independent-2.sh
# Candidate sources are taken from the fixed SHA; only the review files come from
# this folder. Everything is built in a temporary directory.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
first=25a449952ffb4ca585c18e4ae46d73dabe0ab4a4       # object of the first review
candidate=1528583a1b259d1fc8a2f8393673623746fde91d
approved=b1a13920a987207a06ab7b0733921e023399f95e    # CODEC.md, DECISION §59
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.3.1
flags=(-q -w -abstract-large-number -Q . Idris)
echo "Candidate $candidate; Rocq $(rocq c --print-version)"

# 0. Sources. Only CodecSpec.v changed since the first review; without comments
# it differs in three sentences.
test "$(git -C "$root" diff --name-only "$first" "$candidate" -- "$src" | grep -v 'W11_STATUS\.md$')" = "$src/CodecSpec.v"
test "$(git -C "$root" diff --name-only e0a-w13-accepted "$candidate" -- "$src" | grep '\.v$')" = "$src/CodecSpec.v"
codec=research/evidence-agent/CODEC.md
test "$(git -C "$root" diff --unified=0 "$approved" "$candidate" -- $codec | grep '^@@' | cut -d' ' -f1-4)" = '@@ -3 +3 @@'
a1=research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
test "$(git -C "$root" rev-parse "e0a-a1-r5-frozen:$a1")" = "$(git -C "$root" rev-parse "$candidate:$a1")"
git -C "$root" show "$first:$src/CodecSpec.v" > "$work/first.v"
git -C "$root" show "$candidate:$src/CodecSpec.v" > "$work/second.v"
cat > "$work/sentences.py" <<'PY'
import re, sys
def sentences(path):
    text, out, depth, quoted, i = open(path, encoding='utf-8').read(), '', 0, False, 0
    while i < len(text):
        if not quoted and text.startswith('(*', i): depth += 1; i += 2; continue
        if not quoted and depth and text.startswith('*)', i): depth -= 1; i += 2; continue
        if depth == 0:
            if text[i] == '"': quoted = not quoted
            out += text[i]
        i += 1
    assert depth == 0 and not quoted
    out, res, cur, quoted = re.sub(r'\s+', ' ', out) + ' ', [], '', False
    for a, b in zip(out, out[1:] + ' '):
        cur += a
        if a == '"': quoted = not quoted
        if a == '.' and b == ' ' and not quoted: res.append(cur.strip()); cur = ''
    assert not cur.strip()
    return res
a, b = sentences(sys.argv[1]), sentences(sys.argv[2])
assert len(a) == len(b)
head = re.compile(r'(?:Definition|Fixpoint|Inductive|Record) (\w+)')
names = [head.match(x).group(1) for x in b if head.match(x)]
assert names == [head.match(x).group(1) for x in a if head.match(x)]
changed = [head.match(y).group(1) for x, y in zip(a, b) if x != y]
print(len(names), 'definitions, changed:', *changed)
PY
diff=$(python3 -I "$work/sentences.py" "$work/first.v" "$work/second.v")
test "$diff" = '113 definitions, changed: C3_codec C4_any Obj_codec'
echo "Sources: $diff; CODEC.md = approved text but line 3; A1-r5 = frozen"

# 1. CodecSpec compiles with its declarative closure alone.
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
cd "$work/$src"
closure=$(rocq dep -sort -Q . Idris CodecSpec.v | tr ' ' '\n' | sed 's#^\./##' | grep '\.v$')
if grep -E '(Alg|Refl)\.v$|^GateA|^GateB' <<<"$closure"; then exit 1; fi
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis)([^A-Za-z0-9_]|$)' CodecSpec.v; then exit 1; fi
mkdir "$work/iso"
for m in $closure; do cp "$m" "$work/iso/"; done
cd "$work/iso"
for m in $closure; do rocq compile "${flags[@]}" "$m"; done
echo "CodecSpec: compiles with $(wc -w <<<"$closure") modules, none *Alg, *Refl, GateA*, GateB*"

# 2. The module of this review needs CodecSpec only.
audit() {
  rocq compile "${flags[@]}" "$1.v" > "$1.log" 2>&1 || { cat "$1.log"; exit 1; }
  local n; n=$(grep -c '^Print Assumptions' "$1.v")
  test "$n" = "$(grep -c '^Closed under the global context$' "$1.log")"
  echo "$1: $n results closed"
}
cp "$here/IndependentW11Defs2.v" .
audit IndependentW11Defs2

# 3. The readers of the first review over the unchanged enc and Enc. In a copy
# the two proofs that used the old premises are adapted and the corollary of the
# old Obj_codec is dropped; every other line is kept.
python3 -I - "$here/IndependentW11.v" > IndependentW11.v <<'PY'
import sys
text = open(sys.argv[1], encoding='utf-8').read()
def once(old, new):
    global text
    assert text.count(old) == 1, old
    text = text.replace(old, new)
once('split; [intros t _; apply K|intros t _; apply L].', 'split; [intros t _; apply K|exact L].')
once('Proof. intros L ds T F n I B H. apply C4_from_C3; auto. intro m. apply H. Qed.',
     'Proof. exact C4_from_C3. Qed.')
start = text.index('Corollary Obj_codec_holds'); end = text.index('Qed.\n', start) + 5
text = text[:start] + text[end:]
once('Print Assumptions Obj_codec_holds.\n', '')
sys.stdout.write(text)
PY
audit IndependentW11
git -C "$root" show "$approved:$codec" > "$work/CODEC.md"
python3 -I "$here/tables_to_rocq.py" "$work/CODEC.md" "$work/iso" > TablesW11.v
audit TablesW11
cat > ReadersW11.v <<'V'
(* The changed formulas with real readers, and the decisions on W11-D-04, 05. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types TextSpec CodecSpec.
From Idris Require IndependentW11 IndependentW11Defs2.
Import ListNotations.
Theorem Obj_codec_exists : forall s n, exists dec, Obj_codec s n dec.
Proof.
  intros s n. destruct (IndependentW11.laws_without_fits s) as [dec [_ [H [J _]]]].
  exists (IndependentW11Defs2.obj_dec n (fun m => dec (RUnder m))).
  apply IndependentW11Defs2.Obj_codec_from_values.
  intro m. split; [exact (H (RUnder m))|exact (J (RUnder m))].
Qed.
(* One reader prs gives C1r, and its dec gives C1 and C2 together. *)
Theorem one_reader : forall s, exists prs,
  let dec := fun t b => match prs t b with Some (v, []) => Some v | _ => None end in
  C1r_codec s prs /\ C1_codec s dec /\ C2_codec s dec.
Proof.
  intro s. exists (fun t => IndependentW11.rd_prs (IndependentW11.rd_all s t)).
  split; [|split]; intro t; [intros _; apply IndependentW11.rd_C1r
    |intros _; exact (IndependentW11.rd_C1 (IndependentW11.rd_all s t))
    |exact (IndependentW11.rd_C2 (IndependentW11.rd_all s t))].
Qed.
(* The laws of the primitive kinds with Lawful_over cover every Option and Pat
   that CodecSpec uses. *)
Theorem parameters : forall s,
  (Lawful u64 /\ Lawful (dig s) /\ (forall tag, Lawful (@sid tag)) /\
   (forall tag, Lawful (@did s tag)) /\ Lawful fBytes /\ Lawful fText) /\
  Lawful (fOption u64) /\ (forall tag, Lawful (fOption (@sid tag))) /\
  (forall tag, Lawful (fOption (@did s tag))) /\ Lawful (fOption (fPageRequest s)) /\
  (forall tag, Lawful (fPat (@sid tag))) /\ (forall tag, Lawful (fPat (@did s tag))).
Proof.
  intro s.
  assert (Lawful u64 /\ Lawful (dig s) /\ (forall tag, Lawful (@sid tag)) /\
    (forall tag, Lawful (@did s tag)) /\ Lawful fBytes /\ Lawful fText) as P.
  { split; [|split; [|split; [|split; [|split]]]]; try intro tag; apply IndependentW11.rd_lawful;
      first [exact IndependentW11.rd_u64|exact (IndependentW11.rd_num _)
            |exact IndependentW11.rd_sid|exact (IndependentW11.rd_did s)
            |exact IndependentW11.rd_bytes|exact IndependentW11.rd_text]. }
  split; [exact P|]. destruct P as [U [D [S [I _]]]].
  pose proof IndependentW11.Lawful_over_holds as O.
  split; [apply O, U|]. split; [intro; apply O, S|]. split; [intro; apply O, I|].
  split; [apply O, IndependentW11.rd_lawful, IndependentW11.rd_preq|].
  split; intro; apply O; auto.
Qed.
Print Assumptions Obj_codec_exists.
Print Assumptions one_reader.
Print Assumptions parameters.
V
audit ReadersW11
used=$(grep -oE 'f(Option|Pat) (\(?f[A-Z]\w*|u64|dig|sid|did)' CodecSpec.v | sort -u | tr '\n' ';')
echo "Option and Pat in CodecSpec: $used"

# 4. Kernel recheck.
rocq check -o -silent -Q . Idris Idris.CodecSpec Idris.IndependentW11Defs2 Idris.IndependentW11 \
  Idris.TablesW11 Idris.ReadersW11 > check.log 2>&1 || { tail -n 40 check.log; exit 1; }
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log
done
echo "rocq check -o: code 0, no axioms ($(( $(date +%s) - began )) s)"
echo "INDEPENDENT-2 PASS $candidate"

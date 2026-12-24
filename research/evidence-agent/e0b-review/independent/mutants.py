"""Spoil one place in a copy of the E0b files, run ../reproduce.sh and tell whether it noticed.

The copy is a clone of HEAD in the directory TMPDIR, the repository is not touched. After a change in
a Rocq file the search of check_rules.py is skipped, it does not read these files. The last entry of
RUNS is not a mutant but the condition that the review proposes for AccOn, with the examples dated anew.
Usage: mutants.py [name...]     exit 0 if every result is the recorded one
"""
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
ROOT = Path(subprocess.run(["git", "-C", str(HERE), "rev-parse", "--show-toplevel"], capture_output=True, text=True, check=True).stdout.strip())
RULES = 'python3 -B -I "$here/check_rules.py" "$here/README.md" >rules.out 2>&1 & rules=$!'
OWN = "rc_reviewer (rep_core rp') = rc_reviewer (rep_core rp) /\\ w <= w')"
LATER = lambda a, o: f"(w <= w' \\/ rc_iss (rep_core {a}) <= Nat.min (rc_iss (rep_core {o})) w')"
SPEC, ADR = "../E0B.md", "../../../docs/adr/0017-review-registry.md"

RUNS = {     # name: (is it noticed, [(file, what stands there, what is put there)])
 # The force and the status.
 "own objection only strictly later": (True, [("E0bReview.v", OWN, OWN.replace("<=", "<"))]),
 "own objection only by the same protocol": (True, [("E0bReview.v", OWN, OWN.replace("w <= w'", "rc_proto (rep_core rp') = rc_proto (rep_core rp) /\\ w <= w'"))]),
 "revoked keys only in the policy": (True, [("E0bReview.v", "In a (auth pi ++ reg_editors g) /\\ auth_key a = k", "In a (auth pi) /\\ auth_key a = k")]),
 "any actor by the list of reviewers": (True, [("E0bReview.v", "(L = auth pi /\\ ec_actor (ev_core e) = rc_reviewer (rep_core rp)) \\/ L = reg_editors g", "L = auth pi \\/ L = reg_editors g")]),
 "exp inclusive": (True, [("E0bReview.v", "(cc_tlang cc) rp /\\ t < rc_exp (rep_core rp)", "(cc_tlang cc) rp /\\ t <= rc_exp (rep_core rp)")]),
 "until inclusive": (True, [("E0bReview.v", "auth_from a <= w < auth_until a /\\ ~ RevK pi g k", "auth_from a <= w <= auth_until a /\\ ~ RevK pi g k")]),
 "a registry of any policy": (True, [("E0bReview.v", "rv = Some g /\\ reg_ppid g = policy_id pi", "rv = Some g /\\ policy_id pi = policy_id pi")]),
 # S7 and S8.
 "S7 a revocation is taken back": (True, [("CheckAuthority.v", "(auth_revoked b = auth_revoked a \\/ auth_revoked a = None).", "(auth_revoked b = auth_revoked a \\/ auth_revoked a = None \\/ auth_revoked b = None).")]),
 "S7 from at the last row": (True, [("CheckAuthority.v", "forall x, In x rows -> row_w x < t.", "forall x, In x rows -> row_w x <= t.")]),
 "S8 new on another translation": (True, [("E0bReach.v", "rc_claim (rep_core r) = rc_claim (rep_core rp) /\\", "rc_claim (rep_core r) = rc_claim (rep_core r) /\\")]),
 "S8 new Accept already over": (False, [("E0bReach.v", "(rc_verdict (rep_core r) = Accept -> w < rc_exp (rep_core r))", "(rc_verdict (rep_core r) = Accept -> w0 <= w0)")]),
 "S8 moments go back": (False, [("E0bReach.v", "(forall y, In y (reg_rows g) -> row_w y <= row_w x) /\\", "(forall y, In y (reg_rows g) -> row_w y <= row_w y) /\\")]),
 "S8 one body many times": (False, [("E0bReach.v", "In (RowR w' rp') (reg_rows g) -> rep_core rp' <> c)", "In (RowR w' rp') (reg_rows g) -> rep_core rp' <> c \\/ w' < w)"),
    ("CheckReach.v", "intros w' r' [Q|[]] E; injection Q as _ <-; congruence", "intros w' r' [Q|[]]; left; intro E; injection Q as _ <-; congruence")]),
 "S8 an event by any list": (False, [("E0bReach.v", "(exists L, Right pi g e rp L /\\", "(exists L, (Right pi g e rp L \\/ L = auth pi) /\\"),
    ("CheckReach.v", "split; [exists editors2; split; [now right|exact A2]|].", "split; [exists editors2; split; [left; now right|exact A2]|]."),
    ("CheckWitness.v", "exists (reg_editors (registry_w sum_hash [])).\n    split; [now right|].", "exists (reg_editors (registry_w sum_hash [])).\n    split; [left; now right|].")]),
 "S8 a device takes unsigned events": (False, [("E0bReach.v", "(BodyE c) (ev_sig e) = true end.\nTheorem", "(BodyE c) (ev_sig e) = true \\/ True end.\nTheorem"),
    ("E0bReach.v", "[split; [apply J|exact Ok]|exact Ok].", "[split; [apply J|exact Ok]|left; exact Ok].")]),
 # Statements, bytes, tables, texts.
 "CONS (4) without the end": (False, [("E0bTheorems.v", "(trb_vu tr) /\\ trb_vu tr <= tr_vu ta)", "(trb_vu tr) /\\ trb_vu tr <= trb_vu tr)"),
    ("CheckTheorems.v", "split; [exact Et|exact (proj1 V)].", "split; [exact Et|apply Nat.le_refl].")]),
 "the two reasons swapped": (True, [("E0bCodec.v", "By_review review_unavailable => 26 | By_review review_negative => 27", "By_review review_unavailable => 27 | By_review review_negative => 26")]),
 "a row of the cases": (True, [("README.md", "| 24 | | 5, затем 1 | 1 |", "| 24 | | 5, затем 1 | 1, 5 |")]),
 "a row of the histories": (True, [("README.md", "| `review_negative` | Unreviewed | `review_negative` |\n| 11 |", "| `review_negative` | Unreviewed | Unreviewed |\n| 11 |")]),
 "fields of ReportCore in the text": (True, [(SPEC, "iss: u64, exp: u64, why: dig` |\n| `Report`", "exp: u64, iss: u64, why: dig` |\n| `Report`")]),
 "nine formulas and rows in the texts": (False, [
    (SPEC, "∧ rp′.reviewer = rp.reviewer ∧ w ≤ w′)", "∧ rp′.reviewer = rp.reviewer ∧ w < w′)"),
    (SPEC, "∧ ae.from ≤ w < ae.until ∧ ¬RevK(k)", "∧ ae.from ≤ w ≤ ae.until"),
    (SPEC, "| `Supersede` на любой другой отчёт | теряет силу | сохраняет силу |", "| `Supersede` на любой другой отчёт | сохраняет силу | теряет силу |"),
    (SPEC, "ValidAcc(rp) :⇔ AccOn(rp) ∧ t < rp.exp", "ValidAcc(rp) :⇔ AccOn(rp)"),
    (SPEC, "| Ключ отозван в любой записи любого списка | не действует | действует |", "| Ключ отозван в любой записи любого списка | действует | не действует |"),
    (SPEC, "- **CLOSE, закрывающая строка не открывает.**", "- Закрывающая строка не открывает."),
    (SPEC, "∧ (b.revoked = a.revoked ∨ a.revoked = None)", ""),
    (SPEC, "нет ни Accept с `claim = d`, ни события, называющего возражение из Γ′ с `claim = d`", "нет ничего"),
    (ADR, "Возражение лишает силы прежние Accept автора | Rocq |", "Возражение прежних Accept не затрагивает | Rocq |")]),
 # The rules of check_rules.py.
 "rules: own objection only strictly later": (False, [("check_rules.py", "n.verdict in NEG and w <= wn and\n", "n.verdict in NEG and w < wn and\n")]),
 "rules: until inclusive": (False, [("check_rules.py", "a[0].frm <= w < a[0].until and x.key not in", "a[0].frm <= w <= a[0].until and x.key not in")]),
 "rules: an objection of an unknown author": (False, [("check_rules.py", 'if bug == "Reject needs trust" else standing)(', 'if bug == "Reject needs trust" else lambda *a: True)(')]),
 "rules: a revoked key only in its list": (True, [("check_rules.py", "for a in auth + edit if a.revoked is not None", "for a in auth if a.revoked is not None")]),
 # The proposal: an objection also ends an Accept of its author with a date not later than its own.
 "PROPOSED own objection by its date": (False, [
    ("E0bReview.v", OWN, OWN.replace("w <= w'", LATER("rp", "rp'"))),
    ("CheckForce.v", "(id_eqb (rc_reviewer (rep_core r)) (rc_reviewer (rep_core rp)) && (w <=? w'))",
     "(id_eqb (rc_reviewer (rep_core r)) (rc_reviewer (rep_core rp)) &&\n  ((w <=? w') || (rc_iss (rep_core rp) <=? Nat.min (rc_iss (rep_core r)) w')))"),
    ("CheckForce.v", "rc_reviewer (rep_core rp) /\\ w <= w'.\nProof.", "rc_reviewer (rep_core rp) /\\ " + LATER("rp", "r") + ".\nProof."),
    ("CheckForce.v", "!andb_true_iff, id_eqb_spec, Nat.leb_le in H. destruct H as [O H].", "!andb_true_iff, orb_true_iff, id_eqb_spec, !Nat.leb_le in H. destruct H as [O H]."),
    ("CheckForce.v", "simpl. rewrite !andb_true_iff, id_eqb_spec, Nat.leb_le.", "simpl. rewrite !andb_true_iff, orb_true_iff, id_eqb_spec, !Nat.leb_le."),
    ("CheckForce.v", "rc_reviewer (rep_core rp) /\\ w <= w')).\nProof.", "rc_reviewer (rep_core rp) /\\ " + LATER("rp", "r") + ")).\nProof."),
    ("CheckStatus.v", "rc_reviewer (rep_core r) = rc_reviewer (rep_core rp) -> w' < w.",
     "rc_reviewer (rep_core r) = rc_reviewer (rep_core rp) ->\n        w' < w /\\ Nat.min (rc_iss (rep_core r)) w' < rc_iss (rep_core rp)."),
    ("CheckStatus.v", "repeat split; try easy; try apply L; try apply T. intros w' r B W.\n    apply Nat.nle_gt. intro Z. apply O. now exists w', r.",
     "split; [reflexivity|]. split; [reflexivity|]. split; [exact L|]. split; [exact A|]. split; [exact T|].\n"
     "    split; [exact X|]. split; [exact K|]. intros w' r B W.\n    split; apply Nat.nle_gt; intro Z; apply O; exists w', r; tauto."),
    ("CheckCases.v", "Definition accA3 := says 3 5 A Accept.", "Definition accA3 := dated 3 40 3 5 A Accept."),
    ("CheckCases.v", "says 6 13 A Accept; withdraw 7 E 1", "dated 6 40 6 13 A Accept; withdraw 7 E 1")]),
}


def run(copy, name, changes):
    here = copy / HERE.relative_to(ROOT)
    subprocess.run(["git", "-C", str(copy), "checkout", "-q", "--", "."], check=True)
    for file, old, new in changes:
        path = here / file
        text = path.read_text(encoding="utf-8")
        assert old in text, (name, file, old)
        path.write_text(text.replace(old, new, 1), encoding="utf-8")
    files = {file for file, _, _ in changes}
    script = here / "reproduce.sh"
    command = [str(script)]
    if files == {"check_rules.py"}:
        command = ["python3", "-B", "-I", str(here / "check_rules.py"), str(here / "README.md")]
    elif "README.md" not in files:
        text = script.read_text(encoding="utf-8")
        assert RULES in text
        script.write_text(text.replace(RULES, "echo skipped >rules.out & rules=$!"), encoding="utf-8")
    start = time.time()
    done = subprocess.run(["timeout", "900", *command], capture_output=True, text=True, cwd=copy)
    lines = [x.strip() for x in (done.stdout + done.stderr).splitlines()]
    errors = [lines[i - 1] for i, x in enumerate(lines) if x.startswith("Error") and i]
    where = next((x for x in errors + lines if x in errors or x.startswith("DIFF") or "differ: " in x and not x.endswith("none")), "")
    return done.returncode != 0, time.time() - start, where[:70] if done.returncode else ""


def main():
    wrong = 0
    with tempfile.TemporaryDirectory(prefix="idris-e0b-mutants.") as top:
        copy = Path(top) / "copy"
        subprocess.run(["git", "clone", "-q", "--no-hardlinks", str(ROOT), str(copy)], check=True)
        os.environ.setdefault("IDRIS_ROCQ_CACHE", str(Path(top) / "cache"))
        for name in sys.argv[1:] or RUNS:
            want, changes = RUNS[name]
            noticed, seconds, where = run(copy, name, changes)
            wrong += noticed != want
            word = "noticed" if noticed else "passes" if name.startswith("PROPOSED") else "NOT noticed"
            print(f"{word:11} {name:42} {seconds:4.0f} s  {where}{'' if noticed == want else '  UNEXPECTED'}", flush=True)
    print("mutants:", "as recorded" if not wrong else f"{wrong} unexpected")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())

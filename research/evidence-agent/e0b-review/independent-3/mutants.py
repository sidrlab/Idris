"""Spoil one new definition, statement or text in a clone, run ../reproduce.sh and tell whether it noticed.
The harness is that of ../independent-2/mutants.py, only the list is new. Definitions are spoiled together
with their computation and, where it is needed, with the proof that depends on them.
Usage: mutants.py [name...]     exit 0 if every result is the recorded one
"""
import importlib.util
import sys
from pathlib import Path

spec = importlib.util.spec_from_file_location("harness", Path(__file__).resolve().parent.parent / "independent-2/mutants.py")
harness = importlib.util.module_from_spec(spec)
spec.loader.exec_module(harness)
SPEC = harness.SPEC
OLD_EXP, OLD_REF = "(rc_verdict (rep_core r1) = Accept -> w < rc_exp (rep_core r1))", "(implb_ref _ _ _ (acceptb_ref _) _ (Nat.ltb_lt _ _))"
harness.RUNS = {
 "an unsigned report disowns": (False, [
    ("E0bReview.v", "let c := rep_core rp in rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true /\\\n  exists a, In a (auth pi) /\\ auth_reviewer a = rc_reviewer c", "let c := rep_core rp in orb (rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp)) true = true /\\\n  exists a, In a (auth pi) /\\ auth_reviewer a = rc_reviewer c"),
    ("CheckForce.v", "Definition authenticb (rp : Report) : bool := sigR rp &&", "Definition authenticb (rp : Report) : bool := orb (sigR rp) true &&"),
    ("CheckRows.v", "destruct (Ok _ I) as [_ [S (b & J & _)]]. split; [exact S|].", "destruct (Ok _ I) as [_ [S (b & J & _)]]. split; [now rewrite S|].")]),
 "a report on another translation disowns": (True, [
    ("E0bReview.v", "In (RowR w' o) (reg_rows g) /\\ rc_claim (rep_core o) = rc_claim (rep_core rp) /\\", "In (RowR w' o) (reg_rows g) /\\ rc_claim (rep_core o) = rc_claim (rep_core o) /\\"),
    ("CheckForce.v", "| RowR w' o => id_eqb (rc_claim (rep_core o)) (rc_claim (rep_core rp)) &&", "| RowR w' o => id_eqb (rc_claim (rep_core o)) (rc_claim (rep_core o)) &&")]),
 "a replacement by an Accept that is over": (True, [
    ("E0bReach.v", OLD_EXP, OLD_EXP.replace("w < rc_exp (rep_core r1)", "w = w")),
    ("CheckRefusals.v", "(negb (acceptb (rc_verdict (rep_core r1))) || (w <? rc_exp (rep_core r1)))", "(negb (acceptb (rc_verdict (rep_core r1))) || (w =? w))"),
    ("CheckRefusals.v", OLD_EXP, OLD_EXP.replace("w < rc_exp (rep_core r1)", "w = w")),
    ("CheckRefusals.v", OLD_REF + " in H. tauto.", OLD_REF.replace("Nat.ltb_lt", "Nat.eqb_eq") + " in H. tauto."),
    ("CheckRefusals.v", OLD_REF + ". tauto.", OLD_REF.replace("Nat.ltb_lt", "Nat.eqb_eq") + ". tauto.")]),
 "a device does not ask who the author is": (True, [
    ("E0bReach.v", "| RowR w rp => Formed w rp /\\ KnownR p pi rp (rc_tlang (rep_core rp))", "| RowR w rp => Formed w rp /\\ rv_sig_ok p (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) = true")]),
 "LAST with the same date": (False, [
    ("CheckRows.v", "rc_iss (rep_core o) < rc_iss (rep_core a).\nProof.", "rc_iss (rep_core o) <= rc_iss (rep_core a).\nProof."),
    ("CheckRows.v", "& _ & _ & _ & N) I C V W. apply Nat.nle_gt.", "& _ & _ & _ & N) I C V W. apply Nat.lt_le_incl, Nat.nle_gt.")]),
 "the text has no LAST": (True, [(SPEC, "- **LAST, последнее слово за автором.**", "- Последнее слово за автором.")]),
 "the text compares only the moments": (False, [(SPEC, "Authentic(rp′) ∧ (w ≤ w′ ∨ rp.iss ≤ rp′.iss)", "Authentic(rp′) ∧ w ≤ w′")]),
}
if __name__ == "__main__":
    sys.exit(harness.main())

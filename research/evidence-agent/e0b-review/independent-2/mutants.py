"""Spoil one place of the new formulas in a clone, run ../reproduce.sh and tell whether it noticed.

Where it is possible the definition and its computation are spoiled together, so that only the tables and
the theorems can notice it. The entries "without min" are the change that the review proposes for S-14: the
first one changes the three places of Rocq, the second one also the two rows of README.md that follow from
it. After a change in Rocq the search of check_rules.py is skipped, it does not read these files.
The clone is made in TMPDIR, the repository is not touched.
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
SPEC, ADR = "../E0B.md", "../../../docs/adr/0017-review-registry.md"
DATE, DATEB = "rc_iss (rep_core rp) <= Nat.min (rc_iss (rep_core o)) w'", "(rc_iss (rep_core rp) <=? Nat.min (rc_iss (rep_core o)) w')"
REF = "now rewrite andb_true_iff, orb_true_iff, id_eqb_spec, !Nat.leb_le."
HELD = "w' < w /\\ Nat.min (rc_iss (rep_core r)) w' < rc_iss (rep_core rp)."
LANGB = "(acceptb (rc_verdict (rep_core rp)) && id_eqb (rc_tlang (rep_core rp)) l)"
NOMIN = [("E0bReview.v", DATE, "rc_iss (rep_core rp) <= rc_iss (rep_core o)"),
         ("CheckForce.v", DATEB, "(rc_iss (rep_core rp) <=? rc_iss (rep_core o))"),
         ("CheckStatus.v", HELD, "w' < w /\\ rc_iss (rep_core r) < rc_iss (rep_core rp).")]

RUNS = {     # name: (is it noticed, [(file, what stands there, what is put there)])
 # Definitions together with their computation.
 "the same moment does not end an Accept": (True, [
    ("E0bReview.v", "(w <= w' \\/ rc_iss", "(w < w' \\/ rc_iss"), ("CheckForce.v", "((w <=? w') || (rc_iss", "((w <? w') || (rc_iss"),
    ("CheckForce.v", REF, "now rewrite andb_true_iff, orb_true_iff, id_eqb_spec, Nat.ltb_lt, Nat.leb_le."), ("CheckStatus.v", HELD, HELD.replace("w' < w /", "w' <= w /"))]),
 "the same date does not end an Accept": (True, [
    ("E0bReview.v", DATE, DATE.replace("<=", "<")), ("CheckForce.v", DATEB, DATEB.replace("<=?", "<?")),
    ("CheckForce.v", REF, "now rewrite andb_true_iff, orb_true_iff, id_eqb_spec, Nat.leb_le, Nat.ltb_lt."), ("CheckStatus.v", HELD, HELD.replace("w' < rc", "w' <= rc"))]),
 "an objection has to name the language": (True, [
    ("E0bReview.v", "Listed w rp /\\ rc_verdict (rep_core rp) <> Accept /\\ KnownR rp l.", "Listed w rp /\\ (rc_verdict (rep_core rp) <> Accept /\\ rc_tlang (rep_core rp) = l) /\\ KnownR rp l."),
    ("CheckForce.v", "(negb (acceptb (rc_verdict (rep_core rp))) && (sigR rp", "(negb (acceptb (rc_verdict (rep_core rp))) && id_eqb (rc_tlang (rep_core rp)) l && (sigR rp"),
    ("CheckForce.v", "rewrite !andb_true_iff, negb_true_iff, id_eqb_spec, knownb_ref, <- not_true_iff_false, acceptb_ref.", "rewrite !andb_true_iff, negb_true_iff, !id_eqb_spec, knownb_ref, <- not_true_iff_false, acceptb_ref.")]),
 # Definitions alone.
 "an Accept may name any language": (True, [("E0bReview.v", "rc_verdict (rep_core rp) = Accept /\\ rc_tlang (rep_core rp) = l.", "rc_verdict (rep_core rp) = Accept /\\ l = l.")]),
 "S8 does not ask for the authority of a report": (True, [("E0bReach.v", "repid rp = report_id c /\\ TrustR p pi g w rp (rc_tlang c) /\\", "repid rp = report_id c /\\ KnownR p pi rp (rc_tlang c) /\\")]),
 "a device takes rows of the future": (True, [("E0bReach.v", "(forall x, In x (reg_rows g) -> RowOk x) /\\ By now g.", "(forall x, In x (reg_rows g) -> RowOk x) /\\ By now (mkRegistry (reg_ppid g) [] []).")]),
 "a device does not compare the editors": (True, [("E0bReach.v", "S7 (reg_rows g) (reg_editors g) (reg_editors g').\nEnd", "S7 (reg_rows g) (reg_editors g) (reg_editors g).\nEnd")]),
 "published by any change of the lists": (True, [("E0bReach.v", "reg_ppid g' = policy_id pi' -> OneOwner pi' g' ->", "reg_ppid g' = policy_id pi' -> OneOwner pi g ->")]),
 # Statements with their proofs.
 "RECV without Continues": (False, [("CheckRows.v", "Fits s Hash n p now pi' g' /\\ Continues pi g pi' g'.", "Fits s Hash n p now pi' g' /\\ Continues pi g pi g."), ("CheckRows.v", "split; [|exact C].", "split; [|apply continues_itself].")]),
 "DET in one direction": (False, [("CheckOutput.v", "Allowed p rp e rv u U <-> U = gate_b p rp e rv u.", "Allowed p rp e rv u U -> U = gate_b p rp e rv u."), ("CheckOutput.v", "split; [intro A; exact (one_output U _ A B)|]. now intros ->.", "intro A. exact (one_output U _ A B).")]),
 # Tables and texts.
 "a refused row is called accepted": (True, [("README.md", "| 14 | Accept A с датой 2, как у своего Reject | отклонена |", "| 14 | Accept A с датой 2, как у своего Reject | принята |")]),
 "a refused revision is called accepted": (True, [("README.md", "| 9 | Момент строки 10 | отклонена |", "| 9 | Момент строки 10 | принята |")]),
 "tlang after reviewer in the table of bytes": (True, [(SPEC, "`claim: dig, tlang: u64, reviewer: u64, proto: dig", "`claim: dig, reviewer: u64, tlang: u64, proto: dig")]),
 "five formulas and a statement in the text": (False, [
    (SPEC, "rp.iss ≤ min(rp′.iss, w′))", "rp.iss ≤ rp′.iss)"), (SPEC, "RowOk(x) ∧ x.w ≤ now", "RowOk(x)"), (SPEC, "∧ rp.tlang = lang ∧ TrustR(w,rp,lang)\n                   ∧", "∧ TrustR(w,rp,lang)\n                   ∧"),
    (SPEC, "Follows(y,x)      :⇔ y.w ≤ x.w ∧ body(y) ≠ body(x)", "Follows(y,x)      :⇔ y.w ≤ x.w"), (SPEC, "a.key = b.key → a.reviewer = b.reviewer", "a.key = b.key → a.proto = b.proto"),
    (SPEC, "- **CHAIN, ревизии можно пропускать, возврата нет.**", "- Ревизии можно пропускать, возврата нет.")]),
 # check_rules.py.
 "rules: the date counts without min": (True, [("check_rules.py", 'said = n.iss if bug == "a date from the future counts" else min(n.iss, wn)', "said = n.iss")]),
 # The proposal.
 "without min, the old tables": (True, NOMIN),
 "without min": (False, NOMIN + [("README.md", "| 34 | | 1 с датой из будущего, затем 5, E снял первый | 5 |", "| 34 | | 1 с датой из будущего, затем 5, E снял первый | — |"),
    ("README.md", "свой Reject принят в такт 5 с датой 60 | принята |", "свой Reject принят в такт 5 с датой 60 | отклонена |")]),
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
    elif files != {"README.md"}:
        text = script.read_text(encoding="utf-8")
        assert RULES in text
        script.write_text(text.replace(RULES, "echo skipped >rules.out & rules=$!"), encoding="utf-8")
    start = time.time()
    done = subprocess.run(["timeout", "900", *command], capture_output=True, text=True, cwd=copy)
    lines = [x.strip() for x in (done.stdout + done.stderr).splitlines()]
    errors = [lines[i - 1] for i, x in enumerate(lines) if x.startswith("Error") and i]
    where = next((x for x in errors + lines if x in errors or x.startswith("DIFF") or "failed: " in x and not x.endswith("none")
                  or "differ: " in x and not x.endswith("none")), "")
    return done.returncode != 0, time.time() - start, where[-90:] if done.returncode else ""


def main():
    wrong = 0
    with tempfile.TemporaryDirectory(prefix="idris-e0b-mutants.") as top:
        copy = Path(top) / "copy"
        subprocess.run(["git", "clone", "-q", "--shared", str(ROOT), str(copy)], check=True)
        os.environ.setdefault("IDRIS_ROCQ_CACHE", str(Path(top) / "cache"))
        for name in sys.argv[1:] or RUNS:
            want, changes = RUNS[name]
            noticed, seconds, where = run(copy, name, changes)
            wrong += noticed != want
            print(f"{'noticed' if noticed else 'NOT noticed':11} {name:46} {seconds:4.0f} s  {where}{'' if noticed == want else '  UNEXPECTED'}", flush=True)
    print("mutants:", "as recorded" if not wrong else f"{wrong} unexpected")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())

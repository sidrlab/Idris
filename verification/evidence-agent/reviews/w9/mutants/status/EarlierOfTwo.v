(* Disowned takes the lesser of the date and of the admission of the objection: case 34.
   change ReviewSpec
   - (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
   + (w <= w' \/ rc_iss (rep_core rp) <= Nat.min w' (rc_iss (rep_core o))).
   target ReviewRefl left_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [dated 90 99 2 1 A Reject; accA3; withdraw 9 E 1] EF ABC accA3.
  apply (in_nil (a := report accA3)). apply (proj2 H). in_force_since 3. not_disowned.
Qed.
Print Assumptions refuted.

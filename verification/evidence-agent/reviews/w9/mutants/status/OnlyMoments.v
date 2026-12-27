(* Disowned compares only the moments: case 32.
   change ReviewSpec
   - (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
   + w <= w'.
   target ReviewRefl left_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [dated 6 40 7 1 A Reject; dated 5 40 8 5 A Accept; withdraw 9 E 1] EF ABC (dated 5 40 8 5 A Accept).
  apply (in_nil (a := report (dated 5 40 8 5 A Accept))). apply (proj2 H). in_force_since 8. not_disowned.
Qed.
Print Assumptions refuted.

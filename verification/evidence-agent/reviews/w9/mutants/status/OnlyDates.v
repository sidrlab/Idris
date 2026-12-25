(* Disowned compares only the dates: case 42, both admitted at one tick.
   change ReviewSpec
   - (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
   + rc_iss (rep_core rp) <= rc_iss (rep_core o).
   target ReviewRefl left_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [dated 3 40 4 1 A Reject; dated 5 40 4 5 A Accept; withdraw 9 E 1] EF ABC (dated 5 40 4 5 A Accept).
  apply (in_nil (a := report (dated 5 40 4 5 A Accept))). apply (proj2 H). in_force_since 4. not_disowned.
Qed.
Print Assumptions refuted.

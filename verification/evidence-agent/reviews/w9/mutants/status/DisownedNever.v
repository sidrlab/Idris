(* Disowned is always false: case 24.
   change ReviewSpec
   - Authentic o /\ (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
   + Authentic o /\ (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)) /\ False.
   target ReviewRefl left_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [accA; rejA3] EF ABC accA.
  apply (in_nil (a := report accA)). apply (proj2 H). in_force_since 2. not_disowned.
Qed.
Print Assumptions refuted.

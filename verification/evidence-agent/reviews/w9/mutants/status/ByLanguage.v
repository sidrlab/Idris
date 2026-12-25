(* Only an objection for the same language disowns: case 39.
   change ReviewSpec
   - Authentic o /\ (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
   + rc_tlang (rep_core o) = rc_tlang (rep_core rp) /\ Authentic o /\ (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
   target ReviewRefl left_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [accA; naming 7 (dated 3 40 3 9 (scope 51 Any A') Reject)] EF (scope 51 (OneOf [mkId 7]) A' :: ABC) accA.
  apply (in_nil (a := report accA)). apply (proj2 H). in_force_since 2. not_disowned.
Qed.
Print Assumptions refuted.

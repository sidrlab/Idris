(* No registry is taken as an empty one: tick 18.
   change ReviewSpec
   - | Withheld review_unavailable => ~ exists g, Has g
   + | Withheld review_unavailable => rv <> None /\ ~ exists g, Has g
   - exists g, Has g /\ ~ (exists rp, Neg g rp) /\ ~ exists rp, ValidAcc g rp
   + rv = None \/ exists g, Has g /\ ~ (exists rp, Neg g rp) /\ ~ exists rp, ValidAcc g rp
   target ReviewRefl st_b_status *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_status.
Proof.
  intro H. specialize (H rv0 (policy ABC) None cc_a 10 (Withheld review_unavailable)).
  assert (S : Status rv0 (policy ABC) None cc_a 10 (Withheld review_unavailable)) by (apply H; vm_compute; reflexivity).
  destruct S as [N _]. now apply N.
Qed.
Print Assumptions refuted.

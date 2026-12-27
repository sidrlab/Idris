(* A valid Accept is stronger than an objection: tick 6.
   change ReviewSpec
   - exists g, Has g /\ exists rp, Neg g rp⏎
   + exists g, Has g /\ (exists rp, Neg g rp) /\ ~ exists rp, ValidAcc g rp⏎
   - exists g, Has g /\ ~ (exists rp, Neg g rp) /\ V <> []
   + exists g, Has g /\ V <> []
   target ReviewRefl st_b_status *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_status.
Proof.
  intro H. specialize (H rv0 (policy ABC) (Some (registry EF [rejA; accB])) cc_a 39 (Withheld review_negative)).
  assert (S : Status rv0 (policy ABC) (Some (registry EF [rejA; accB])) cc_a 39 (Withheld review_negative)) by (apply H; vm_compute; reflexivity).
  destruct S as (g & [E _] & _ & N). injection E as <-. apply N. exists (report accB).
  split; [apply accs_ref; vm_compute; auto|cbn; lia].
Qed.
Print Assumptions refuted.

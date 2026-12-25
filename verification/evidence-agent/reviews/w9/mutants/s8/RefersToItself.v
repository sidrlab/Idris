(* A report may replace itself: row 27.
   change RegistrySpec
   - new <> ec_target c /\ exists w1 r1,
   + exists w1 r1,
   target RegistryRefl namesb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowE 5 (act 5 rej_1 (Supersede (repid rej_1))))).
  split; [all_of; by_ref followsb_ref|]. exists rej_1. split; [|by_ref trustEb_ref].
  split; [exists 3; vm_compute; tauto|]. split; [reflexivity|]. intros new E. injection E as <-.
  exists 3, rej_1. split; [now left|]. split; [reflexivity|]. split; [reflexivity|discriminate].
Qed.
Print Assumptions refuted.

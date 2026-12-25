(* A replacement may be about another translation: row 29.
   change RegistrySpec
   - repid r1 = new /\ rc_claim (rep_core r1) = rc_claim (rep_core rp) /\
   + repid r1 = new /\
   target RegistryRefl namesb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowE 5 (act 5 rej_1 (Supersede (repid acc_other))))).
  split; [all_of; by_ref followsb_ref|]. exists rej_1. split; [|by_ref trustEb_ref].
  split; [exists 3; vm_compute; tauto|]. split; [reflexivity|]. intros new E. injection E as <-.
  split; [vm_compute; discriminate|]. exists 4, acc_other. split; [do 3 right; now left|]. split; [reflexivity|cbn; lia].
Qed.
Print Assumptions refuted.

(* A replacement may be an Accept that has ended: row 30.
   change RegistrySpec
   - rc_claim (rep_core r1) = rc_claim (rep_core rp) /\⏎    (rc_verdict (rep_core r1) = Accept -> w < rc_exp (rep_core r1)).
   + rc_claim (rep_core r1) = rc_claim (rep_core rp).
   target RegistryRefl namesb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowE 5 (act 5 rej_1 (Supersede (repid acc_short))))).
  split; [all_of; by_ref followsb_ref|]. exists rej_1. split; [|by_ref trustEb_ref].
  split; [exists 3; vm_compute; tauto|]. split; [reflexivity|]. intros new E. injection E as <-.
  split; [vm_compute; discriminate|]. exists 4, acc_short. split; [do 2 right; now left|]. now split.
Qed.
Print Assumptions refuted.

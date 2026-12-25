(* A report joins without a trusted author: row 6.
   change RegistrySpec
   - Formed w rp /\ TrustR p pi g w rp (rc_tlang (rep_core rp)) /\
   + Formed w rp /\
   target RegistryRefl joinsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowR 5 (rep 58 2 4 50 Accept 5 40))).
  split; [all_of; by_ref followsb_ref|]. split; [by_ref formedb_ref|]. intros _; rewrite <- left_ref; vm_compute; discriminate.
Qed.
Print Assumptions refuted.

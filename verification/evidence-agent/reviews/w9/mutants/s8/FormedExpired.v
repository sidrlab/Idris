(* An Accept may have ended before its admission: row 12.
   change RegistrySpec
   - rc_iss c <= w < rc_exp c)
   + rc_iss c <= w)
   target RegistryRefl formedb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowR 5 (rep 58 2 3 50 Accept 2 5))).
  split; [all_of; by_ref followsb_ref|]. split; [split; [vm_compute; reflexivity|cbn; lia]|]. split; [by_ref trustRb_ref|]. intros _; rewrite <- left_ref; vm_compute; discriminate.
Qed.
Print Assumptions refuted.

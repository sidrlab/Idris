(* An Accept joins although its author has left it: row 14.
   change RegistrySpec
   - TrustR p pi g w rp (rc_tlang (rep_core rp)) /\⏎      (rc_verdict (rep_core rp) = Accept -> ~ Disowned p pi g w rp)
   + TrustR p pi g w rp (rc_tlang (rep_core rp))
   target RegistryRefl joinsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowR 5 (rep 58 2 1 50 Accept 2 40))).
  split; [all_of; by_ref followsb_ref|]. split; [by_ref formedb_ref|by_ref trustRb_ref].
Qed.
Print Assumptions refuted.

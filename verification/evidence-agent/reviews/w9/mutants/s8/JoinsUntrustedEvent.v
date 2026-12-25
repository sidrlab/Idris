(* An event joins without a trusted actor: row 24.
   change RegistrySpec
   - Refers g w e rp /\ TrustE p pi g w e rp (rc_tlang (rep_core rp)) end.
   + Refers g w e rp end.
   target RegistryRefl joinsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowE 5 (act 2 rej_1 Withdraw))).
  split; [all_of; by_ref followsb_ref|]. exists rej_1.
  split; [exists 3; now left|]. split; [reflexivity|discriminate].
Qed.
Print Assumptions refuted.

(* A registry may have a report of an unknown author: revision 6.
   change RegistrySpec
   - Formed w rp /\ KnownR p pi rp (rc_tlang (rep_core rp))
   + Formed w rp
   target RegistryRefl row_okb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_fits.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s 9 (pi_2) (offered (two ++ [RowR 9 (rep 58 2 4 50 Reject 5 40)]))).
  split; [reflexivity|]. split; [one_owner|]. split; [pairs_of; by_ref followsb_ref|].
  split; [all_of; by_ref formedb_ref|each_row; cbn; lia].
Qed.
Print Assumptions refuted.

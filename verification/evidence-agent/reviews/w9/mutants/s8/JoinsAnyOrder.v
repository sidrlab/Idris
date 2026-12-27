(* A row may join with an earlier moment: row 2.
   change RegistrySpec
   - (forall y, In y (reg_rows g) -> Follows y x) /\
   + (forall y, In y (reg_rows g) -> row_body y <> row_body x) /\
   target RegistryRefl joinsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowR 3 (rep 58 2 3 50 Accept 3 40))).
  split; [all_of; vm_compute; discriminate|]. split; [by_ref formedb_ref|]. split; [by_ref trustRb_ref|]. intros _; rewrite <- left_ref; vm_compute; discriminate.
Qed.
Print Assumptions refuted.

(* A registry may have one body twice: revision 17.
   change RegistrySpec
   - ForallOrdPairs Follows (reg_rows g)
   + ForallOrdPairs (fun y x => row_w y <= row_w x) (reg_rows g)
   target RegistryRefl fitsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_fits.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s 9 (pi_2) (offered (two ++ [RowR 9 acc_2]))).
  split; [reflexivity|]. split; [by_ref one_ownerb_ref|]. split; [pairs_of; cbn; lia|]. split; [all_of; by_ref row_okb_ref|each_row; cbn; lia].
Qed.
Print Assumptions refuted.

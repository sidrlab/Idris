(* The moments of a registry may decrease: revision 18.
   change RegistrySpec
   - ForallOrdPairs Follows (reg_rows g)
   + ForallOrdPairs (fun y x => row_body y <> row_body x) (reg_rows g)
   target RegistryRefl fitsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_fits.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s 9 (pi_2) (offered (two ++ [RowE 9 (act 5 rej_1 Withdraw); RowR 8 acc_3]))).
  split; [reflexivity|]. split; [by_ref one_ownerb_ref|].
  split; [pairs_of; vm_compute; discriminate|]. split; [all_of; by_ref row_okb_ref|each_row; cbn; lia].
Qed.
Print Assumptions refuted.

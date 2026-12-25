(* A row may be admitted after the time of the device: revision 19.
   change RegistrySpec
   - RowOk pi g x) /\ By now g.
   + RowOk pi g x) /\ (By now g \/ True).
   target RegistryRefl fitsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_fits.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s 9 (pi_2) (offered (two ++ [RowR 10 acc_3]))).
  split; [reflexivity|]. split; [by_ref one_ownerb_ref|]. split; [pairs_of; by_ref followsb_ref|]. split; [all_of; by_ref row_okb_ref|now right].
Qed.
Print Assumptions refuted.

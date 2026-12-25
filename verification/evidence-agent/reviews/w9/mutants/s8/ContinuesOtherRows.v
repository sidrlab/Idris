(* The rows of the last pair may be lost: revision 21.
   change RegistrySpec
   - (exists new, reg_rows g' = reg_rows g ++ new) /\ S7
   + S7
   target RegistryRefl continuesb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_continues.
Proof.
  intro H. refused (H (pol 1 three_reviewers) (reg 1 [full 5] two) (pi_2) (offered [RowR 4 acc_2])).
  split; by_ref s7b_ref.
Qed.
Print Assumptions refuted.

(* A registry issued to another policy fits: revision 3.
   change RegistrySpec
   - reg_ppid g = policy_id pi /\ Owned pi g /\ ForallOrdPairs
   + Owned pi g /\ ForallOrdPairs
   target RegistryRefl fitsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_fits.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s 9 (pi_2) (reg 1 [full 5] two)).
  split; [by_ref one_ownerb_ref|]. split; [pairs_of; by_ref followsb_ref|]. split; [all_of; by_ref row_okb_ref|each_row; cbn; lia].
Qed.
Print Assumptions refuted.

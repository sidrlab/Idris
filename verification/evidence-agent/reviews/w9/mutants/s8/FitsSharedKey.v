(* A key may belong to two people: revision 20.
   change RegistrySpec
   - reg_ppid g = policy_id pi /\ Owned pi g /\ ForallOrdPairs
   + reg_ppid g = policy_id pi /\ ForallOrdPairs
   target RegistryRefl fitsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_fits.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s 9 (pol 2 (three_reviewers ++ [mkAuthEntry (mkId 4) (mkId 12) (mkId 51) Any 9 90 None])) (offered two)).
  split; [reflexivity|]. split; [pairs_of; by_ref followsb_ref|]. split; [all_of; by_ref row_okb_ref|each_row; cbn; lia].
Qed.
Print Assumptions refuted.

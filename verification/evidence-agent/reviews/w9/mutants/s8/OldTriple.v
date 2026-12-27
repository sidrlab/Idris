(* A new entry may repeat the triple of another entry: revision 35.
   change ReviewSpec
   - NoDup (map auth_triple L2) /\⏎  forall b, In b L2 -> grants L1 (auth_reviewer b) (auth_proto b) (auth_key b) = [].
   + NoDup (map auth_triple L2).
   target RegistryRefl newtriplesb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_s7.
Proof.
  intro H. refused (H two (three_reviewers) (three_reviewers ++ [ent 3 50 Any 5 100 None])).
  exists (three_reviewers), ([ent 3 50 Any 5 100 None]). split; [reflexivity|]. split; [|constructor; [easy|constructor]].
  split; [|all_of; by_ref afterb_ref]. repeat (apply Forall2_cons || apply Forall2_nil); by_ref keptb_ref.
Qed.
Print Assumptions refuted.

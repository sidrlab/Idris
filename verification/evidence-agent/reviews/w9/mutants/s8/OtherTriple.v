(* The triple of an entry may change: revision 32.
   change ReviewSpec
   - Holds (auth_reviewer a) (auth_proto a) (auth_key a) b /\⏎  auth_tl
   + auth_tl
   target RegistryRefl keptb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_s7.
Proof.
  intro H. refused (H two (three_reviewers) (two_reviewers ++ [ent 3 51 Any 0 100 None])).
  exists (two_reviewers ++ [ent 3 51 Any 0 100 None]), ([]). split; [reflexivity|]. split; [|split; [constructor|easy]].
  split; [|all_of; by_ref afterb_ref]. repeat (apply Forall2_cons || apply Forall2_nil); (split; [reflexivity|]; split; [reflexivity|]; split; now left).
Qed.
Print Assumptions refuted.

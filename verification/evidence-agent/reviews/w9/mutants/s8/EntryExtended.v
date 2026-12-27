(* The end of an entry may move forward: revision 27.
   change ReviewSpec
   - (auth_until b < auth_until a /\ After rows (auth_until b))
   + After rows (auth_until b)
   target RegistryRefl keptb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_s7.
Proof.
  intro H. refused (H two (three_reviewers) (two_reviewers ++ [ent 3 50 Any 0 101 None])).
  exists (two_reviewers ++ [ent 3 50 Any 0 101 None]), ([]). split; [reflexivity|]. split; [|split; [constructor|easy]].
  split; [|all_of; by_ref afterb_ref]. repeat (apply Forall2_cons || apply Forall2_nil); try (split; [now split|]; split; [reflexivity|]; split; [reflexivity|]; split; [now left|now left]).
  split; [now split|]. split; [reflexivity|]. split; [reflexivity|]. split; [right; by_ref afterb_ref|now left].
Qed.
Print Assumptions refuted.

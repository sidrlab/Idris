(* The languages of an entry may change: revision 30.
   change ReviewSpec
   - auth_tl b = auth_tl a /\ auth_from b = auth_from a /\
   + auth_from b = auth_from a /\
   target RegistryRefl keptb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_s7.
Proof.
  intro H. refused (H two (three_reviewers) (two_reviewers ++ [ent 3 50 (OneOf [mkId 2]) 0 100 None])).
  exists (two_reviewers ++ [ent 3 50 (OneOf [mkId 2]) 0 100 None]), ([]). split; [reflexivity|]. split; [|split; [constructor|easy]].
  split; [|all_of; by_ref afterb_ref]. repeat (apply Forall2_cons || apply Forall2_nil); (split; [now split|]; split; [reflexivity|]; split; now left).
Qed.
Print Assumptions refuted.

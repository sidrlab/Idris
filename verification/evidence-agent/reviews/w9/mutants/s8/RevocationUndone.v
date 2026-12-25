(* A revocation may be taken back: revision 29.
   change ReviewSpec
   - After rows (auth_until b))) /\⏎  (auth_revoked b = auth_revoked a \/ auth_revoked a = None).
   + After rows (auth_until b))).
   target RegistryRefl keptb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_s7.
Proof.
  intro H. refused (H two (two_reviewers ++ [ent 3 50 Any 0 100 (Some 0)]) (three_reviewers)).
  exists (three_reviewers), ([]). split; [reflexivity|]. split; [|split; [constructor|easy]].
  split; [|all_of; by_ref afterb_ref]. repeat (apply Forall2_cons || apply Forall2_nil); (split; [now split|]; split; [reflexivity|]; split; [reflexivity|now left]).
Qed.
Print Assumptions refuted.

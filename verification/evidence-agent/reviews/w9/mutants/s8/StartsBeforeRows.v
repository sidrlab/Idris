(* A new entry may start before a row that is admitted: revision 34.
   change ReviewSpec
   - Forall2 (Kept rows) L L1 /\ forall b, In b L2 -> After rows (auth_from b).
   + Forall2 (Kept rows) L L1.
   target RegistryRefl s7b_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_s7.
Proof.
  intro H. refused (H two (three_reviewers) (three_reviewers ++ [ent 4 50 Any 4 100 None])).
  exists (three_reviewers), ([ent 4 50 Any 4 100 None]). split; [reflexivity|]. split; [|by_ref newtriplesb_ref].
  repeat (apply Forall2_cons || apply Forall2_nil); by_ref keptb_ref.
Qed.
Print Assumptions refuted.

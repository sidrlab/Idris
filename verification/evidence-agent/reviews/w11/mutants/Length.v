(* Bytes without the length: 07 ‖ ⟨⟩ = ⟨⟩ ‖ 07. The value of skeleton is Bytes. *)
From Stdlib Require Import List.
From Idris Require Import Types CodecSpec CaseBase.
Import ListNotations.
Theorem refuted : ~ C3 fBytes /\ forall s, ~ C3_codec s.
Proof.
  assert (N : ~ C3 fBytes).
  { intro H. destruct (H (bs [7]) [] [] (bs [7])) as [E _]; [fits|fits|reflexivity|].
    discriminate E. }
  split; [exact N|]. intros s H. exact (N (H (RUnder LSkeleton))).
Qed.
Print Assumptions refuted.

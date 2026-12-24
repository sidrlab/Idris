(* enc loses the body of SX: ⟨1, 99, 07⟩ and ⟨1, 99, ⟨⟩⟩ get the same bytes. *)
From Stdlib Require Import List.
From Idris Require Import Types W2Types CodecSpec CaseBase.
Import ListNotations.
Theorem refuted : forall d, ~ C1_codec s1 d.
Proof.
  intros d H. assert (F : Fits s1 RSItem) by fits. specialize (H RSItem F).
  assert (K : forall b, Enc fBytes b -> Enc (fSItem s1) (SX (mkId 1) 99 b)).
  { intros b B. split; [fits|]. split; [fits|]. split; [|exact B].
    intros [E|[E|[]]]; discriminate E. }
  assert (B1 : Enc fBytes (bs [7])) by fits. assert (B2 : Enc fBytes []) by fits.
  pose proof (H _ (K _ B1)) as H1. pose proof (H _ (K _ B2)) as H2.
  change (enc (fmt s1 RSItem) (SX (mkId 1) 99 (bs [7]))) with
    (enc (fmt s1 RSItem) (SX (mkId 1) 99 [])) in H1.
  rewrite H1 in H2. discriminate H2.
Qed.
Print Assumptions refuted.

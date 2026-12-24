(* One string for input-O and input-H: ⟨1, ⟨⟩⟩ gives the same object. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types CodecSpec CaseBase.
Import ListNotations.
Theorem refuted : forall s n, ~ C4 s n.
Proof.
  intros s n H. assert (E : existT LabelTy LInputO (1, []) = existT LabelTy LInputH (1, [])).
  { apply H; [split; [fits|split; [fits|constructor]]..|reflexivity]. }
  apply (f_equal (fun x => match projT1 x with LInputO => true | _ => false end)) in E.
  discriminate E.
Qed.
Print Assumptions refuted.

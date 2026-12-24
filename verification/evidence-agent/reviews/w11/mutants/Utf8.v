(* The longer form C0 80 of U+0000 is read. *)
From Stdlib Require Import List.
From Idris Require Import Types CodecSpec CodecAlg CaseBase.
Import ListNotations.
Theorem refuted : ~ C2 fText (dec pText).
Proof.
  intro H. assert (R : dec pText (bs (n8 2 ++ [192; 128])) = Some [0]) by (vm_compute; reflexivity).
  apply H in R as [_ R]. vm_compute in R. discriminate R.
Qed.
Print Assumptions refuted.

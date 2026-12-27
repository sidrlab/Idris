(* A damaged SQ becomes SX: the frame with the tag 0, pid = 1 and the body 07. *)
From Stdlib Require Import List.
From Idris Require Import Types W2Types CodecSpec CodecAlg CodecTypesAlg CaseBase.
Import ListNotations.
Theorem refuted : ~ C2_codec s1 (fun t => dec (prs s1 t)).
Proof.
  intro H. specialize (H RSItem (bs (n8 0 ++ n8 1 ++ n8 1 ++ [7])) (SX (mkId 1) 0 (bs [7]))).
  destruct H as [(_ & _ & N & _) _]; [vm_compute; reflexivity|]. apply N. now left.
Qed.
Print Assumptions refuted.

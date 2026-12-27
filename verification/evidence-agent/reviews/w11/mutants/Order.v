(* The order of a set is not checked: the anchors ⟨2, 1⟩ are read. *)
From Stdlib Require Import List Lia.
From Idris Require Import Types W2Types CodecSpec CodecAlg CodecTypesAlg CaseBase.
Import ListNotations.
Theorem refuted : ~ C2_codec s1 (fun t => dec (prs s1 t)).
Proof.
  intro H. specialize (H RPageSt (bs ([1; 4] ++ n8 0 ++ n8 2 ++ [2; 1]))
    (Verified (mkId 4) [] [mkId 2; mkId 1])).
  destruct H as [(_ & _ & _ & S & _) _]; [vm_compute; reflexivity|].
  change (2 < 1) in S. lia.
Qed.
Print Assumptions refuted.

(* dec does not check the end of the string: enc(5) ‖ 00 is read as 5. *)
From Stdlib Require Import List.
From Idris Require Import Types CodecSpec CodecAlg CaseBase.
Import ListNotations.
Theorem refuted : ~ C2 u64 (dec (pNat 8)).
Proof.
  intro H. assert (R : dec (pNat 8) (enc u64 5 ++ bs [0]) = Some 5) by (vm_compute; reflexivity).
  apply H in R as [_ R]. vm_compute in R. discriminate R.
Qed.
Print Assumptions refuted.

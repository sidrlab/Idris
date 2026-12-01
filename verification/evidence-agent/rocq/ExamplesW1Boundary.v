From Stdlib Require Import List Arith Bool.
From Idris Require Import Types BoundarySpec BoundaryAlg BoundaryRefl.
Import ListNotations.
Definition e_boundary := mkEntry (mkId 1) (mkId 2) None (mkId 3)
  4 [97] [] [] [4] (mkId 5).
Definition no_oracle : gbw_type := fun _ _ _ _ => Some false.
Definition unknown_oracle : gbw_type := fun _ _ _ _ => None.
Definition yes_oracle : gbw_type := fun _ _ _ _ => Some true.
Example att_does_not_override_no : bstat no_oracle e_boundary 0 = BNo.
Proof. reflexivity. Qed.
Example att_resolves_unknown : bstat unknown_oracle e_boundary 0 = BYes.
Proof. reflexivity. Qed.
Example missing_att_is_unknown : bstat unknown_oracle e_boundary 1 = BUnk.
Proof. reflexivity. Qed.
Example reflection_outside_text : BoundaryOK yes_oracle e_boundary 100.
Proof. apply L4_1. reflexivity. Qed.

Example balanced_isolate : inline_safeb [8294;97;8297] = true.
Proof. vm_compute. reflexivity. Qed.
Example negative_prefix_rejected : inline_safeb [8297;8294] = false.
Proof. vm_compute. reflexivity. Qed.
Example unmatched_initiator_rejected : inline_safeb [8294] = false.
Proof. vm_compute. reflexivity. Qed.
Example paragraph_break_rejected : inline_safeb [10] = false.
Proof. vm_compute. reflexivity. Qed.
Example bidi_control_rejected : bidi_ctrlb [8234] = true.
Proof. vm_compute. reflexivity. Qed.
Example direction_marks_allowed : bidi_ctrlb [8206;8207;1564] = false.
Proof. vm_compute. reflexivity. Qed.

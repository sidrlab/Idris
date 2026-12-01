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

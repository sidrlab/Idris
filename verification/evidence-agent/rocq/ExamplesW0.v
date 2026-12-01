(* Synthetic model tests. No source books or private data. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types GenericSpec GenericAlg OrderInstances TextAlg ManifestSpec ManifestAlg.
Import ListNotations.
Definition S0 := mkScheme 32.
Definition unknown_g : gbw_type := fun _ _ _ _ => None.
Definition false_g : gbw_type := fun _ _ _ _ => Some false.
Definition entry0 : Entry :=
  mkEntry (mkId 1) (mkId 10) (Some 3) (mkId 7) 0
    [97;98] [] [99] [0;2] (mkId 1).
Definition entry1 : Entry :=
  mkEntry (mkId 2) (mkId 10) (Some 3) (mkId 7) 1
    [98;99] [97] [] [1;3] (mkId 2).
Definition conflicting : Entry :=
  mkEntry (mkId 2) (mkId 10) (Some 3) (mkId 7) 1
    [120;99] [97] [] [1;3] (mkId 2).
Definition anchor0 : Anchor :=
  mkAnchor (mkId 5) (mkId 10) 0 3 (mkId 8) (mkId 0)
    [49] verified (mkBasis 1 None (mkId 1)).
Definition good := mkManifest 1 [entry0;entry1] [anchor0].
Example canon_nat : sort_uniq NatOrder [3;1;3;2;1] = [1;2;3].
Proof. vm_compute. reflexivity. Qed.
Example valid_overlap : wf_K S0 unknown_g good = true.
Proof. vm_compute. reflexivity. Qed.
Example reject_overlap :
  wf_K S0 unknown_g (mkManifest 1 [entry0;conflicting] [anchor0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example reject_duplicate :
  wf_K S0 unknown_g (mkManifest 1 [entry0;entry0] [anchor0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example reject_att_contradiction : wf_K S0 false_g good = false.
Proof. vm_compute. reflexivity. Qed.
Example window_absolute_offset : at_pos entry1 1 = Some 98.
Proof. reflexivity. Qed.
Example consistent_locator : slice (txt entry0) 1 1 = slice (txt entry1) 0 1.
Proof. reflexivity. Qed.

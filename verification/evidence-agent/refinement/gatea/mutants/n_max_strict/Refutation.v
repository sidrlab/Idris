(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: a skeleton must have fewer than N_max items. One item is refused where N_max
   is 1. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types InputAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

Definition s : Types.Scheme := Types.mkScheme 32.

Example one_item_is_refused : gate_valid_skeleton 4 1%u64 unknown = Ok false.
Proof. vm_compute. reflexivity. Qed.
Example the_model_allows_it : InputAlg.wf_unit s (num 1%u64) (absSk unknown) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Gat3.
Proof.
  intro Gat3. destruct (Gat3 s eq_refl) as [Unit _].
  specialize (Unit 1%u64 unknown 4 (le_n _)).
  rewrite one_item_is_refused, the_model_allows_it in Unit. discriminate Unit.
Qed.
Print Assumptions refuted.

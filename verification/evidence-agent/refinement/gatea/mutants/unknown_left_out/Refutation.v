(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: `decide` leaves out an item of an unknown kind. The unit has one item fewer than
   the skeleton. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types W2Types ManifestSpec ManifestAlg ManifestRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

Definition items : slice gate_SkeletonItem_t := alloc_vec_Vec_deref unknown.(gate_Skeleton_items).
Definition pi : policy_Policy_t := policy (vec []).

Lemma no_manifest_is_valid :
  ManifestSpec.WF_K (W2Types.gp_scheme params) (W2Types.gp_gbw params) (absM no_manifest).
Proof. apply ManifestRefl.L3_5. vm_compute. reflexivity. Qed.
Example the_item_has_no_answer :
  gate_decide graphemes (2 + enough_admit no_manifest pi) yes kid no_manifest pi context 50%u64
    items = Ok (vec []).
(* vm_compute would unfold the bound of Vec in the type of the equation. *)
Proof. reflexivity. Qed.

Theorem refuted : ~ Gat4.
Proof.
  intro Gat4. destruct (Gat4 _ graphemes yes params kid no_manifest pi context 50%u64 items
    (fun _ _ _ _ _ => eq_refl) eq_refl no_manifest_is_valid) as (v & Model & R).
  specialize (R (2 + enough_admit no_manifest pi) (le_n _)).
  rewrite the_item_has_no_answer in R. injection R as <-.
  specialize (Model (env no_manifest pi [] [] context 50%u64) [] []). discriminate Model.
Qed.
Print Assumptions refuted.

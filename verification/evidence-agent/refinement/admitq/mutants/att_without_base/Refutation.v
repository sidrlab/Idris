(* SPDX-License-Identifier: MPL-2.0 *)
(* W14, mutant: a position of the text is looked up in att as it is, without base. The entry
   starts at 10, and att confirms the boundary at 11, the position 1 of the text. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

Definition e : manifest_Entry_t := entry 10%u64 (vec []) (text [65; 66]) (vec [11%u64]).

(* The window decides nothing, so the answer is that of att. *)
Definition silent : boundary_Graphemes_t unit := {|
  boundary_Graphemes_t_boundary := fun _ _ _ _ _ => Ok None;
|}.
Definition gbw : Types.gbw_type := fun _ _ _ _ => None.

Example a_confirmed_boundary_is_unknown :
  exists w, boundary_window (S (entry_size e)) e = Ok w /\
    boundary_bstat silent (S (entry_size e)) tt e w 1%u64 = Ok Boundary_Boundary_Unknown.
Proof. eexists. split; vm_compute; reflexivity. Qed.

Theorem refuted : ~ Bnd2.
Proof.
  intro Bnd2. destruct a_confirmed_boundary_is_unknown as (w & W & B).
  destruct (Bnd2 _ silent tt gbw e w 1%u64 (fun _ _ _ _ _ => eq_refl) (ex_intro _ _ W)
    (le_S _ _ (le_n _))) as (b & Model & R).
  specialize (R _ (le_n _)). rewrite B in R. injection R as <-.
  vm_compute in Model. discriminate Model.
Qed.
Print Assumptions refuted.

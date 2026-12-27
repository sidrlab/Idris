(* SPDX-License-Identifier: MPL-2.0 *)
(* W13, mutant: the first Anchor of a position gives its page, and one that names another page
   is ignored. Two Anchors put the position 0 on the pages 1 and 2. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

Definition m : manifest_Manifest_t :=
  manifest (vec []) (vec [anchor one one 1%u64; anchor (small 2) one 2%u64]).
Definition pi : policy_Policy_t := policy (vec []) (vec []) (vec []).

Example a_disputed_position_has_a_page :
  match page_cover (2 + cover_size m pi 0%u64 1%u64) m pi 50%u64 one one 0%u64 1%u64 with
  | Ok c => option_map (fun v => map absNum (alloc_vec_Vec_to_list v)) (page_Cover_pages c) =
      Some [Types.mkId 1 : Types.PageIdx]
  | Fail_ _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Pag1.
Proof.
  intro Pag1. destruct (Pag1 m pi 50%u64 one one 0%u64 1%u64 (le_n _)) as (c & Model & R).
  pose proof a_disputed_position_has_a_page as Pages. rewrite (R _ (le_n _)) in Pages.
  rewrite Pages in Model.
  vm_compute in Model. discriminate Model.
Qed.
Print Assumptions refuted.

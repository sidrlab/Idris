(* SPDX-License-Identifier: MPL-2.0 *)
(* W13, mutant: an Anchor of any revision counts. The only Anchor is of the revision 2, and the
   span is of the revision 1. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

Definition m : manifest_Manifest_t := manifest (vec []) (vec [anchor one (small 2) 1%u64]).
Definition pi : policy_Policy_t := policy (vec []) (vec []) (vec []).

Example an_anchor_of_another_revision_is_used :
  match page_cover (2 + cover_size m pi 0%u64 1%u64) m pi 50%u64 one one 0%u64 1%u64 with
  | Ok c => map absDigest (alloc_vec_Vec_to_list (page_Cover_used c)) = [Types.mkId 1 : Types.AnchorId]
  | Fail_ _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Pag2.
Proof.
  intro Pag2. destruct (Pag2 m pi 50%u64 one one 0%u64 1%u64 (le_n _)) as (c & Model & R).
  pose proof an_anchor_of_another_revision_is_used as Used. rewrite (R _ (le_n _)) in Used.
  rewrite Used in Model.
  vm_compute in Model. discriminate Model.
Qed.
Print Assumptions refuted.

(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: `supported` answers true before it has seen an entry of the revision. An Anchor of a
   revision without entries is accepted. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require ManifestAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

Definition a : slice manifest_Anchor_t := alloc_vec_Vec_deref (vec [{|
  manifest_Anchor_aid := small 40;
  manifest_Anchor_rev := small 10;
  manifest_Anchor_off := 0%u64;
  manifest_Anchor_len := 1%u64;
  manifest_Anchor_fac := small 41;
  manifest_Anchor_page := 7%u64;
  manifest_Anchor_label := vec [];
  manifest_Anchor_st := Manifest_AnchorStatus_Verified;
  manifest_Anchor_basis := {|
    manifest_AnchorBasis_method := 1%u64;
    manifest_AnchorBasis_reviewer := None;
    manifest_AnchorBasis_prov := small 42;
  |};
|}]).
Definition frames : slice snapshot_Frame_t := alloc_vec_Vec_deref (vec []).

Example the_anchor_is_accepted : snapshot_anchored 5 a frames = Ok true.
Proof. vm_compute. reflexivity. Qed.
Example the_model_refuses_it : ManifestAlg.k5b (listing [] (slice_to_list a)) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Snp6.
Proof.
  intro Snp6. specialize (Snp6 a [] frames (Forall2_nil _) 5 (le_n _)).
  rewrite the_anchor_is_accepted, the_model_refuses_it, Bool.andb_false_r in Snp6.
  discriminate Snp6.
Qed.
Print Assumptions refuted.

(* SPDX-License-Identifier: MPL-2.0 *)
(* W14: the values that the counterexamples of the mutants share. Each Refutation.v fills in
   what its mutant treats wrongly. Nothing here depends on the functions of gen/. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Values.

(* The number n in 32 bytes, n < 256. *)
Abbreviation small n := (digest (repeat 0 31 ++ [n])) (only parsing).
Definition one : idris_core_Digest_t := small 1.

Definition entry (base : u64) (cl txt : alloc_vec_Vec char) (att : alloc_vec_Vec u64) :
  manifest_Entry_t := {|
  manifest_Entry_id := one;
  manifest_Entry_rev := one;
  manifest_Entry_rlen := None;
  manifest_Entry_obj := one;
  manifest_Entry_base := base;
  manifest_Entry_txt := txt;
  manifest_Entry_cl := cl;
  manifest_Entry_cr := vec [];
  manifest_Entry_att := att;
  manifest_Entry_orig := one;
|}.
(* A verified Anchor of the facsimile one on the position 0. *)
Definition anchor (aid : idris_core_AnchorId_t) (rev : idris_core_RevId_t)
  (page : idris_core_PageIdx_t) : manifest_Anchor_t := {|
  manifest_Anchor_aid := aid;
  manifest_Anchor_rev := rev;
  manifest_Anchor_off := 0%u64;
  manifest_Anchor_len := 1%u64;
  manifest_Anchor_fac := one;
  manifest_Anchor_page := page;
  manifest_Anchor_label := vec [];
  manifest_Anchor_st := Manifest_AnchorStatus_Verified;
  manifest_Anchor_basis := {|
    manifest_AnchorBasis_method := 1%u64;
    manifest_AnchorBasis_reviewer := None;
    manifest_AnchorBasis_prov := one;
  |};
|}.
Definition manifest (entries : alloc_vec_Vec manifest_Entry_t)
  (anchors : alloc_vec_Vec manifest_Anchor_t) : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := entries;
  manifest_Manifest_anchors := anchors;
|}.

(* A rule on the basis 1 that matches every citation, in force in [0, 90). *)
Definition rule (eff : policy_Effect_t) : policy_Rule_t := {|
  policy_Rule_rid := 1%u64;
  policy_Rule_eff := eff;
  policy_Rule_subj := Policy_Pat_Any;
  policy_Rule_obj := Policy_Pat_Any;
  policy_Rule_ter := Policy_Pat_Any;
  policy_Rule_pur := Policy_Pat_Any;
  policy_Rule_op := Idris_core_Op_Citation;
  policy_Rule_prv := Policy_Pat_Any;
  policy_Rule_basis := 1%u64;
  policy_Rule_from := 0%u64;
  policy_Rule_until := 90%u64;
|}.
(* Fresh in [0, 100); rvb and rve are the revocations of bases and of entries. *)
Definition policy (rules : alloc_vec_Vec policy_Rule_t)
  (rvb : alloc_vec_Vec (idris_core_BasisId_t * idris_core_Time_t))
  (rve : alloc_vec_Vec (idris_core_EvId_t * idris_core_Time_t)) : policy_Policy_t := {|
  policy_Policy_pid := one;
  policy_Policy_iss := 0%u64;
  policy_Policy_delta := 100%u64;
  policy_Policy_rules := rules;
  policy_Policy_rvb := rvb;
  policy_Policy_rvo := vec [];
  policy_Policy_rve := rve;
  policy_Policy_rva := vec [];
  policy_Policy_auth := vec [];
|}.
(* A citation at the moment 50. *)
Definition citation : policy_Req_t := {|
  policy_Req_subj := 1%u64;
  policy_Req_obj := one;
  policy_Req_op := Idris_core_Op_Citation;
  policy_Req_ter := 1%u64;
  policy_Req_pur := 1%u64;
  policy_Req_prv := None;
  policy_Req_at := 50%u64;
|}.

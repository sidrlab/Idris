(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: the values that the counterexamples of the mutants share. Each Refutation.v fills in
   what its mutant treats wrongly. Nothing here depends on the functions of gen/. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types W2Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr ReprAdmitQ ReprGateA Values.

(* The number n in 32 bytes, n < 256. *)
Abbreviation small n := (digest (repeat 0 31 ++ [n])) (only parsing).

(* An entry of the object 20 without contexts. *)
Definition entry (id : idris_core_EvId_t) (rev : idris_core_RevId_t) (rlen : option u64)
  (base : u64) (txt : alloc_vec_Vec char) (att : alloc_vec_Vec u64) : manifest_Entry_t := {|
  manifest_Entry_id := id;
  manifest_Entry_rev := rev;
  manifest_Entry_rlen := rlen;
  manifest_Entry_obj := small 20;
  manifest_Entry_base := base;
  manifest_Entry_txt := txt;
  manifest_Entry_cl := vec [];
  manifest_Entry_cr := vec [];
  manifest_Entry_att := att;
  manifest_Entry_orig := small 30;
|}.
Definition no_manifest : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec [];
  manifest_Manifest_anchors := vec [];
|}.

(* A rule that matches every citation, in force in [60, until). *)
Definition rule (until : idris_core_Time_t) : policy_Rule_t := {|
  policy_Rule_rid := 1%u64;
  policy_Rule_eff := Policy_Effect_Allow;
  policy_Rule_subj := Policy_Pat_Any;
  policy_Rule_obj := Policy_Pat_Any;
  policy_Rule_ter := Policy_Pat_Any;
  policy_Rule_pur := Policy_Pat_Any;
  policy_Rule_op := Idris_core_Op_Citation;
  policy_Rule_prv := Policy_Pat_Any;
  policy_Rule_basis := 1%u64;
  policy_Rule_from := 60%u64;
  policy_Rule_until := until;
|}.
(* Fresh in [0, 100), without revocations. *)
Definition policy (rules : alloc_vec_Vec policy_Rule_t) : policy_Policy_t := {|
  policy_Policy_pid := small 50;
  policy_Policy_iss := 0%u64;
  policy_Policy_delta := 100%u64;
  policy_Policy_rules := rules;
  policy_Policy_rvb := vec [];
  policy_Policy_rvo := vec [];
  policy_Policy_rve := vec [];
  policy_Policy_rva := vec [];
  policy_Policy_auth := vec [];
|}.
Definition context : admit_RequestContext_t := {|
  admit_RequestContext_subj := 1%u64;
  admit_RequestContext_ter := 1%u64;
  admit_RequestContext_pur := 1%u64;
  admit_RequestContext_loc := 1%u64;
  admit_RequestContext_sel := None;
|}.

(* A skeleton of one item, of a kind that the schema does not know. *)
Definition unknown : gate_Skeleton_t := {|
  gate_Skeleton_uid := 500%u64;
  gate_Skeleton_items := vec [Gate_SkeletonItem_Unknown 3%u64 9%u64 (vec [])];
|}.

(* Rust is given the parameter gbw of the model itself; `yes` finds a boundary everywhere. *)
Definition graphemes : boundary_Graphemes_t Types.gbw_type := {|
  boundary_Graphemes_t_boundary := fun g win sot eot j => Ok (g (absT win) sot eot (num j));
|}.
Definition yes : Types.gbw_type := fun _ _ _ _ => Some true.
(* Every skeleton is decoded as `unknown`, the digest of every manifest is 77. *)
Definition kid : idris_core_Digest_t := small 77.
Definition params : W2Types.GateParams := W2Types.mkGateParams (Types.mkScheme 32) 4 yes
  (fun _ => Some (absSk unknown)) (fun _ => None) (fun _ => None) (fun _ => absDigest kid).

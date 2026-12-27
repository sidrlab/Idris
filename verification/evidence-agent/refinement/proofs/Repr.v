(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: the relation between the values of the translated Rust code and the values of the
   accepted model (rocq/Types.v), as functions from Rust to the model: the table
   docs/specs/evidence-core.md, "Представление данных". Definitions only. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.

(* The natural number of a machine integer. *)
Definition num {ty} (x : scalar ty) : nat := Z.to_nat (to_Z x).

(* A digest is the number that its 32 bytes write, the most significant byte first. *)
Definition be_Z (bytes : list u8) : Z :=
  fold_left (fun acc b => 256 * acc + to_Z b)%Z bytes 0%Z.
Definition digest_num (d : idris_core_Digest_t) : nat := Z.to_nat (be_Z (array_to_list d)).
Definition absDigest {tag} (d : idris_core_Digest_t) : Types.Id tag := Types.mkId (digest_num d).
Definition absId (d : idris_core_EvId_t) : Types.EvId := absDigest d.

(* A text is the list of its scalar values. *)
Definition absT (x : slice char) : Types.Text :=
  map (fun c => Z.to_nat (char_to_Z c)) (slice_to_list x).
Definition absText (v : alloc_vec_Vec char) : Types.Text := absT (alloc_vec_Vec_deref v).

Definition absE (e : manifest_Entry_t) : Types.Entry := {|
  Types.eid := absId e.(manifest_Entry_id);
  Types.erev := absDigest e.(manifest_Entry_rev);
  Types.rlen := option_map num e.(manifest_Entry_rlen);
  Types.eobj := absDigest e.(manifest_Entry_obj);
  Types.base := num e.(manifest_Entry_base);
  Types.txt := absText e.(manifest_Entry_txt);
  Types.cl := absText e.(manifest_Entry_cl);
  Types.cr := absText e.(manifest_Entry_cr);
  Types.att := map num (alloc_vec_Vec_to_list e.(manifest_Entry_att));
  Types.orig := absDigest e.(manifest_Entry_orig);
|}.

Definition absStatus (s : manifest_AnchorStatus_t) : Types.AnchorStatus :=
  match s with
  | Manifest_AnchorStatus_Verified => Types.verified
  | Manifest_AnchorStatus_Candidate => Types.candidate
  | Manifest_AnchorStatus_Unavailable => Types.unavailable
  end.

Definition absBasis (b : manifest_AnchorBasis_t) : Types.AnchorBasis := {|
  Types.method := num b.(manifest_AnchorBasis_method);
  Types.reviewer := option_map (fun r => Types.mkId (num r)) b.(manifest_AnchorBasis_reviewer);
  Types.prov := absDigest b.(manifest_AnchorBasis_prov);
|}.

Definition absA (a : manifest_Anchor_t) : Types.Anchor := {|
  Types.aid := absDigest a.(manifest_Anchor_aid);
  Types.arev := absDigest a.(manifest_Anchor_rev);
  Types.aoff := num a.(manifest_Anchor_off);
  Types.alen := num a.(manifest_Anchor_len);
  Types.fac := absDigest a.(manifest_Anchor_fac);
  Types.page := Types.mkId (num a.(manifest_Anchor_page));
  Types.label := absText a.(manifest_Anchor_label);
  Types.ast := absStatus a.(manifest_Anchor_st);
  Types.basis := absBasis a.(manifest_Anchor_basis);
|}.

Definition absM (m : manifest_Manifest_t) : Types.Manifest := {|
  Types.schema := num m.(manifest_Manifest_schema);
  Types.entries := map absE (alloc_vec_Vec_to_list m.(manifest_Manifest_entries));
  Types.anchors := map absA (alloc_vec_Vec_to_list m.(manifest_Manifest_anchors));
|}.

(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: the relation of Repr.v computed on values whose fields differ from one another. The
   goals do not see two exchanged fields of one type (rev and obj, cl and cr) or the bytes of
   a digest in the reverse order: injectivity holds for those too (W12-D-01). *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr Values.

(* The bytes 0, 1, ..., 31: the first one is the most significant, each has its place. In Z,
   because a number of 256 bits cannot be computed in nat. *)
Example digest_big_endian :
  be_Z (array_to_list (digest (map Z.of_nat (seq 0 32)))) =
    0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f%Z.
Proof. vm_compute. reflexivity. Qed.

(* 30 zero bytes, then two given ones. *)
Abbreviation small a b := (digest (repeat 0 30 ++ [a; b])) (only parsing).

Definition entry1 : manifest_Entry_t := {|
  manifest_Entry_id := small 1 2;
  manifest_Entry_rev := small 0 11;
  manifest_Entry_rlen := Some 12%u64;
  manifest_Entry_obj := small 0 13;
  manifest_Entry_base := 14%u64;
  manifest_Entry_txt := text [233; 1576; 2309];
  manifest_Entry_cl := text [65; 66];
  manifest_Entry_cr := text [67];
  manifest_Entry_att := vec [15%u64; 16%u64];
  manifest_Entry_orig := small 0 17;
|}.
Definition entry2 : manifest_Entry_t := {|
  manifest_Entry_id := small 0 21;
  manifest_Entry_rev := small 0 22;
  manifest_Entry_rlen := None;
  manifest_Entry_obj := small 0 23;
  manifest_Entry_base := 24%u64;
  manifest_Entry_txt := text [68];
  manifest_Entry_cl := text [];
  manifest_Entry_cr := text [];
  manifest_Entry_att := vec [];
  manifest_Entry_orig := small 0 25;
|}.
Definition anchor (st : manifest_AnchorStatus_t) (reviewer : option u64) : manifest_Anchor_t := {|
  manifest_Anchor_aid := small 0 31;
  manifest_Anchor_rev := small 0 32;
  manifest_Anchor_off := 33%u64;
  manifest_Anchor_len := 34%u64;
  manifest_Anchor_fac := small 0 35;
  manifest_Anchor_page := 36%u64;
  manifest_Anchor_label := text [73; 86];
  manifest_Anchor_st := st;
  manifest_Anchor_basis := {|
    manifest_AnchorBasis_method := 37%u64;
    manifest_AnchorBasis_reviewer := reviewer;
    manifest_AnchorBasis_prov := small 0 38;
  |};
|}.
Definition sample : manifest_Manifest_t := {|
  manifest_Manifest_schema := 41%u64;
  manifest_Manifest_entries := vec [entry1; entry2];
  manifest_Manifest_anchors := vec [
    anchor Manifest_AnchorStatus_Verified (Some 39%u64);
    anchor Manifest_AnchorStatus_Candidate None;
    anchor Manifest_AnchorStatus_Unavailable None];
|}.

(* Expected: the table of docs/specs/evidence-core.md, "Представление данных", field by
   field. 1 * 256 + 2 = 258. *)
Definition model_anchor (st : Types.AnchorStatus) (reviewer : option Types.ReviewerId) :
  Types.Anchor := {|
  Types.aid := Types.mkId 31;
  Types.arev := Types.mkId 32;
  Types.aoff := 33;
  Types.alen := 34;
  Types.fac := Types.mkId 35;
  Types.page := Types.mkId 36;
  Types.label := [73; 86];
  Types.ast := st;
  Types.basis := {|
    Types.method := 37;
    Types.reviewer := reviewer;
    Types.prov := Types.mkId 38;
  |};
|}.
Example every_field_in_its_place : absM sample = {|
  Types.schema := 41;
  Types.entries := [
    {| Types.eid := Types.mkId 258;
       Types.erev := Types.mkId 11;
       Types.rlen := Some 12;
       Types.eobj := Types.mkId 13;
       Types.base := 14;
       Types.txt := [233; 1576; 2309];
       Types.cl := [65; 66];
       Types.cr := [67];
       Types.att := [15; 16];
       Types.orig := Types.mkId 17 |};
    {| Types.eid := Types.mkId 21;
       Types.erev := Types.mkId 22;
       Types.rlen := None;
       Types.eobj := Types.mkId 23;
       Types.base := 24;
       Types.txt := [68];
       Types.cl := [];
       Types.cr := [];
       Types.att := [];
       Types.orig := Types.mkId 25 |}];
  Types.anchors := [
    model_anchor Types.verified (Some (Types.mkId 39));
    model_anchor Types.candidate None;
    model_anchor Types.unavailable None];
|}.
Proof. vm_compute. reflexivity. Qed.

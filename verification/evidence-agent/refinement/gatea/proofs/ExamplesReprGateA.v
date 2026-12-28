(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: ExamplesReprAdmitQ.v of W14 continued for ReprGateA.v: the functions abs computed on
   values whose fields differ from one another, and on every constructor. The goals do not see
   all exchanges: none of them reads the body of an unknown item (W15-D-01). The relation
   frame_of needs no example: the frames of Snp2 are those that the code computes. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types W2Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr ReprAdmitQ Values ReprGateA.

(* 30 zero bytes, then two given ones: the digest a * 256 + b. *)
Abbreviation small a b := (digest (repeat 0 30 ++ [a; b])) (only parsing).

(* Expected everywhere: the table of docs/specs/evidence-core.md, "Представление данных", field
   by field and constructor by constructor. *)

(*** The skeleton *)

Definition skeleton1 : gate_Skeleton_t := {|
  gate_Skeleton_uid := 1%u64;
  gate_Skeleton_items := vec [
    Gate_SkeletonItem_Unknown 2%u64 3%u64 (vec [4%u8; 200%u8; 5%u8]);
    Gate_SkeletonItem_Quote {|
      admit_QuoteItem_pid := 6%u64;
      admit_QuoteItem_ev := small 1 7;
      admit_QuoteItem_off := 8%u64;
      admit_QuoteItem_len := 9%u64;
      admit_QuoteItem_preq := None;
    |}];
|}.

(* The bytes are shown as numbers: a Byte of the model holds an opaque proof (W15-D-02). *)
Definition shown (s : W2Types.SItem) : W2Types.SItem * list nat :=
  match s with
  | W2Types.SX pid tag body => (W2Types.SX pid tag [], Types.bytes_to_nats body)
  | _ => (s, [])
  end.
Example skeleton_in_place :
  W2Types.sk_uid (absSk skeleton1) = Types.mkId 1 /\
  map shown (W2Types.sk_items (absSk skeleton1)) = [
    (W2Types.SX (Types.mkId 2) 3 [], [4; 200; 5]);
    (W2Types.SQ (Types.mkId 6) (Types.mkId 263) 8 9 None, [])].
Proof. vm_compute. split; reflexivity. Qed.

(*** The unit *)

Definition header1 : gate_UnitHeader_t := {|
  gate_UnitHeader_uid := 11%u64;
  gate_UnitHeader_kid := small 0 12;
  gate_UnitHeader_ppid := small 0 13;
  gate_UnitHeader_c := {|
    admit_RequestContext_subj := 14%u64;
    admit_RequestContext_ter := 15%u64;
    admit_RequestContext_pur := 16%u64;
    admit_RequestContext_loc := 17%u64;
    admit_RequestContext_sel := Some (small 0 18);
  |};
  gate_UnitHeader_at := 19%u64;
|}.
Example unit_in_place :
  absUnit (Gate_ReleaseUnit_Released header1 (vec [
    Gate_ReleaseItem_Unknown 21%u64 22%u64;
    Gate_ReleaseItem_Quote 23%u64 (Core_result_Result_Err Admit_QuoteRefusal_BadSpan)])) =
  W2Types.UnitOk {|
    W2Types.h_uid := Types.mkId 11;
    W2Types.h_kid := Types.mkId 12;
    W2Types.h_ppid := Types.mkId 13;
    W2Types.h_c := {|
      W2Types.c_subj := Types.mkId 14;
      W2Types.c_ter := Types.mkId 15;
      W2Types.c_pur := Types.mkId 16;
      W2Types.c_loc := Types.mkId 17;
      W2Types.c_sel := Some (Types.mkId 18);
    |};
    W2Types.h_t := 19;
  |} [
    {| W2Types.item_pid := Types.mkId 21;
       W2Types.item_kind := W2Types.KX 22;
       W2Types.item_dec := W2Types.DW W2Types.unsupported_type |};
    {| W2Types.item_pid := Types.mkId 23;
       W2Types.item_kind := W2Types.KQ;
       W2Types.item_dec := W2Types.DW W2Types.bad_span |}].
Proof. vm_compute. reflexivity. Qed.

Example refusal_constructors : map (fun w => absUnit (Gate_ReleaseUnit_Withheld w)) [
    Gate_UnitRefusal_MalformedUnit; Gate_UnitRefusal_InvalidSnapshot;
    Gate_UnitRefusal_InvalidPolicy; Gate_UnitRefusal_StalePolicy;
    Gate_UnitRefusal_InvalidUnit] =
  map W2Types.UnitW [
    W2Types.malformed_unit; W2Types.invalid_snapshot;
    W2Types.invalid_policy; W2Types.stale_policy;
    W2Types.invalid_unit].
Proof. reflexivity. Qed.

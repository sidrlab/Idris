(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: Repr.v of W12 and ReprAdmitQ.v of W14 continued for the types that gate_a needs
   besides: the skeleton, the unit that is released or withheld, as functions from Rust to the
   accepted model; the table docs/specs/evidence-core.md, "Представление данных". Then the
   relation between a Frame of snapshot.rs, which the model does not have, and its entry.
   Definitions only, and the bound that the type Byte of the model asks for. *)
From Stdlib Require Import ZArith List Bool Lia.
From Idris Require Types W2Types ManifestSpec.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr ReprAdmitQ.

(*** The skeleton, A1-r5 Def. 7.1 *)

Lemma byte_lt (b : u8) : (num b <? 256) = true.
Proof.
  destruct b as [z H]. unfold num, to_Z. simpl. unfold scalar_in_bounds in H.
  apply andb_true_iff in H. destruct H as [H0 H1]. apply Z.leb_le in H0, H1.
  simpl in H1. unfold u8_max in H1. apply Nat.ltb_lt. lia.
Qed.
Definition absByte (b : u8) : Types.Byte := Types.mkByte (num b) (byte_lt b).

(* The model has one kind more, ST; no value of Rust stands for it. *)
Definition absSItem (s : gate_SkeletonItem_t) : W2Types.SItem :=
  match s with
  | Gate_SkeletonItem_Quote q => absItem q
  | Gate_SkeletonItem_Unknown pid tag body =>
      W2Types.SX (absNum pid) (num tag) (map absByte (alloc_vec_Vec_to_list body))
  end.

Definition absSk (sk : gate_Skeleton_t) : W2Types.Sk := {|
  W2Types.sk_uid := absNum sk.(gate_Skeleton_uid);
  W2Types.sk_items := map absSItem (alloc_vec_Vec_to_list sk.(gate_Skeleton_items));
|}.

(*** The unit, Def. 9.1 and 9.2 *)

Definition absHeader (h : gate_UnitHeader_t) : W2Types.Header := {|
  W2Types.h_uid := absNum h.(gate_UnitHeader_uid);
  W2Types.h_kid := absDigest h.(gate_UnitHeader_kid);
  W2Types.h_ppid := absDigest h.(gate_UnitHeader_ppid);
  W2Types.h_c := absC h.(gate_UnitHeader_c);
  W2Types.h_t := num h.(gate_UnitHeader_at);
|}.

(* The kind and the decision are two fields of the model and one constructor of Rust. *)
Definition absOut (i : gate_ReleaseItem_t) : W2Types.Item :=
  match i with
  | Gate_ReleaseItem_Quote pid d => W2Types.mkItem (absNum pid) W2Types.KQ (absD d)
  | Gate_ReleaseItem_Unknown pid tag =>
      W2Types.mkItem (absNum pid) (W2Types.KX (num tag)) (W2Types.DW W2Types.unsupported_type)
  end.

(* The model has one reason more for a whole unit, invalid_context of G5. *)
Definition absRefusal (w : gate_UnitRefusal_t) : W2Types.Reason :=
  match w with
  | Gate_UnitRefusal_MalformedUnit => W2Types.malformed_unit
  | Gate_UnitRefusal_InvalidSnapshot => W2Types.invalid_snapshot
  | Gate_UnitRefusal_InvalidPolicy => W2Types.invalid_policy
  | Gate_UnitRefusal_StalePolicy => W2Types.stale_policy
  | Gate_UnitRefusal_InvalidUnit => W2Types.invalid_unit
  end.

Definition absUnit (u : gate_ReleaseUnit_t) : W2Types.Unit :=
  match u with
  | Gate_ReleaseUnit_Released h l =>
      W2Types.UnitOk (absHeader h) (map absOut (alloc_vec_Vec_to_list l))
  | Gate_ReleaseUnit_Withheld w => W2Types.UnitW (absRefusal w)
  end.

(*** Frame, internal to snapshot.rs *)

(* f is the frame of e: the fields copied from e are the same values of Rust; lo, hi and the
   window are those of Def. 3.2 and 3.3. *)
Record frame_of (e : manifest_Entry_t) (f : snapshot_Frame_t) : Prop := {
  frame_id : f.(snapshot_Frame_id) = e.(manifest_Entry_id);
  frame_rev : f.(snapshot_Frame_rev) = e.(manifest_Entry_rev);
  frame_obj : f.(snapshot_Frame_obj) = e.(manifest_Entry_obj);
  frame_rlen : f.(snapshot_Frame_rlen) = e.(manifest_Entry_rlen);
  frame_lo : num f.(snapshot_Frame_lo) = ManifestSpec.lo (absE e);
  frame_hi : num f.(snapshot_Frame_hi) = ManifestSpec.hi (absE e);
  frame_win : absText f.(snapshot_Frame_w).(boundary_Window_win) = ManifestSpec.win (absE e);
  frame_sot : f.(snapshot_Frame_w).(boundary_Window_sot) = ManifestSpec.sotb (absE e);
  frame_eot : f.(snapshot_Frame_w).(boundary_Window_eot) = ManifestSpec.eotb (absE e);
}.

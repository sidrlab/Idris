(* SPDX-License-Identifier: Apache-2.0 *)
(* W14: ../../lib of W12 and what admit_q needs besides: `<` and `>`, the literal of u8,
   checked_sub, u64::MAX, the empty array, Vec::new, Vec::len and Vec::push. *)
(* W15: ../../admitq/lib of W14 and what gate_a needs besides: `get` of an index. *)
(* The library of std for the code that Aeneas generates from the slice of W12
   (rocq/W12_STATUS.md, "Библиотека std"). Trusted: that these definitions describe Rust is
   checked in ../LIBRARY.md, not proved. It has only what gen/ and the goals use, and no
   axiom.

   Names, notations and the shape of the definitions follow backends/coq/Primitives.v of
   Aeneas 2e3d4488280bb8a95411db81019a7854a784861f (Apache-2.0,
   https://github.com/AeneasVerif/aeneas), because the generated code expects them. Changed:
   - `char` is a scalar value of Unicode, not an 8-bit character;
   - `usize_max` is a definition, 64 bits, not an axiom;
   - bounds are boolean equations, so two values with the same content are equal;
   - checked_add, the length of a slice, `get` of a range and `deref` of a Vec are defined. *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.

Module Primitives.

Declare Scope Primitives_scope.

(* Result of a translated function: Failure is a panic, OutOfFuel an exhausted bound on the
   iterations of a loop. *)
Inductive error := Failure | OutOfFuel.

Inductive result A :=
| Ok : A -> result A
| Fail_ : error -> result A.
Arguments Ok {_} a.
Arguments Fail_ {_}.

Definition bind {A B} (m : result A) (f : A -> result B) : result B :=
  match m with
  | Fail_ e => Fail_ e
  | Ok x => f x
  end.

Notation "x <- c1 ; c2" := (bind c1 (fun x => c2))
  (at level 61, c1 at next level, right associativity).

(* The value of a result that is Ok by computation; used for literals. *)
Definition eval_result_refl {A} {x} (a : result A) (p : a = Ok x) : A :=
  match a as r return (r = Ok x -> A) with
  | Ok a' => fun _ => a'
  | Fail_ e => fun p' =>
      False_rect _ (eq_ind (Fail_ e)
        (fun e : result A => match e with Ok _ => False | Fail_ _ => True end) I (Ok x) p')
  end p.

(* The type `!`. *)
Inductive Never : Type := .

(*** Integers *)

Inductive scalar_ty := Usize | U8 | U64.

Definition u8_max : Z := 255.
Definition u64_max : Z := 18446744073709551615.
(* The only place that fixes the width of usize. Proofs use the two lemmas below. *)
Definition usize_max : Z := 18446744073709551615.

Lemma usize_max_nonneg : (0 <= usize_max)%Z.
Proof. discriminate. Qed.
Lemma usize_max_u64 : (usize_max <= u64_max)%Z.
Proof. discriminate. Qed.

Definition scalar_max (ty : scalar_ty) : Z :=
  match ty with Usize => usize_max | U8 => u8_max | U64 => u64_max end.

Definition scalar_in_bounds (ty : scalar_ty) (x : Z) : bool :=
  ((0 <=? x) && (x <=? scalar_max ty))%Z.

Definition scalar (ty : scalar_ty) : Type := { x : Z | scalar_in_bounds ty x = true }.
Definition to_Z {ty} (x : scalar ty) : Z := proj1_sig x.

Definition mk_scalar (ty : scalar_ty) (x : Z) : result (scalar ty) :=
  match Sumbool.sumbool_of_bool (scalar_in_bounds ty x) with
  | left H => Ok (exist _ x H)
  | right _ => Fail_ Failure
  end.

(* `as`. Stricter than Rust: a value out of the target range fails and is not truncated. *)
Definition scalar_cast (src_ty tgt_ty : scalar_ty) (x : scalar src_ty) :
  result (scalar tgt_ty) := mk_scalar tgt_ty (to_Z x).

Definition scalar_leb {ty} (x y : scalar ty) : bool := (to_Z x <=? to_Z y)%Z.
Definition scalar_eqb {ty} (x y : scalar ty) : bool := (to_Z x =? to_Z y)%Z.
Definition scalar_ltb {ty} (x y : scalar ty) : bool := (to_Z x <? to_Z y)%Z.

Definition usize := scalar Usize.
Definition u8 := scalar U8.
Definition u64 := scalar U64.

Notation "x %u8" := (eval_result_refl (mk_scalar U8 x) eq_refl) (at level 9).
Notation "x %usize" := (eval_result_refl (mk_scalar Usize x) eq_refl) (at level 9).
Notation "x %u64" := (eval_result_refl (mk_scalar U64 x) eq_refl) (at level 9).
Notation "x s= y" := (scalar_eqb x y) (at level 80) : Primitives_scope.
Notation "x s<= y" := (scalar_leb x y) (at level 80) : Primitives_scope.
Notation "x s< y" := (scalar_ltb x y) (at level 80) : Primitives_scope.
Notation "x s> y" := (scalar_ltb y x) (at level 80) : Primitives_scope.

(* u64::checked_add: the sum in Z, None when it does not fit. *)
Definition U64_checked_add (x y : u64) : option u64 :=
  match mk_scalar U64 (to_Z x + to_Z y) with
  | Ok z => Some z
  | Fail_ _ => None
  end.

(* u64::checked_sub: the difference in Z, None when it is negative. *)
Definition U64_checked_sub (x y : u64) : option u64 :=
  match mk_scalar U64 (to_Z x - to_Z y) with
  | Ok z => Some z
  | Fail_ _ => None
  end.

(* u64::MAX *)
Definition core_num_U64_MAX : u64 := u64_max %u64.

(*** char: a scalar value of Unicode, the set S of A1-r5 §2 *)

Definition char_in_S (n : Z) : bool :=
  ((0 <=? n) && (n <? 0x110000) && negb ((0xD800 <=? n) && (n <=? 0xDFFF)))%Z.
Definition char : Type := { n : Z | char_in_S n = true }.
Definition char_to_Z (c : char) : Z := proj1_sig c.

(*** Arrays, slices, Vec: lists with a bound on the length *)

Definition array (T : Type) (n : usize) : Type :=
  { l : list T | (Z.of_nat (length l) =? to_Z n)%Z = true }.
Definition array_to_list {T n} (a : array T n) : list T := proj1_sig a.

Definition fits_usize {T} (l : list T) : bool := (Z.of_nat (length l) <=? usize_max)%Z.
Definition slice (T : Type) : Type := { l : list T | fits_usize l = true }.
Definition slice_to_list {T} (s : slice T) : list T := proj1_sig s.
Definition alloc_vec_Vec (T : Type) : Type := { l : list T | fits_usize l = true }.
Definition alloc_vec_Vec_to_list {T} (v : alloc_vec_Vec T) : list T := proj1_sig v.

(* <Vec<T> as Deref>::deref: the same elements. *)
Definition alloc_vec_Vec_deref {T} (v : alloc_vec_Vec T) : slice T :=
  exist _ (alloc_vec_Vec_to_list v) (proj2_sig v).

Lemma slice_len_in_bounds {T} (s : slice T) :
  scalar_in_bounds Usize (Z.of_nat (length (slice_to_list s))) = true.
Proof.
  destruct s as [l H]; unfold scalar_in_bounds; simpl; unfold fits_usize in H.
  rewrite H, andb_true_r. apply Z.leb_le. lia.
Qed.
(* [T]::len; gen/ does not call it, the goals do, as the caller of quote_end. *)
Definition slice_len {T} (s : slice T) : usize := exist _ _ (slice_len_in_bounds s).

(* The empty array and `&a[..]`. *)
Definition Array_empty (T : Type) : array T (0 %usize) := exist _ [] eq_refl.
Lemma array_fits {T n} (a : array T n) : fits_usize (array_to_list a) = true.
Proof.
  destruct a as [l H], n as [n Hn]; unfold fits_usize, array_to_list, to_Z in *; simpl in *.
  apply Z.eqb_eq in H. rewrite H.
  unfold scalar_in_bounds in Hn. apply andb_true_iff in Hn. exact (proj2 Hn).
Qed.
Definition array_to_slice {T n} (a : array T n) : slice T := exist _ _ (array_fits a).

(* Vec::new, Vec::len and Vec::push. A push fails when the length would exceed usize; Rust
   panics earlier, beyond isize::MAX bytes, or the allocation fails. *)
Definition alloc_vec_Vec_new (T : Type) : alloc_vec_Vec T := exist _ [] eq_refl.
Definition alloc_vec_Vec_len {T} (v : alloc_vec_Vec T) : usize := slice_len (alloc_vec_Vec_deref v).
Definition alloc_vec_Vec_push {T} (v : alloc_vec_Vec T) (x : T) : result (alloc_vec_Vec T) :=
  let l := alloc_vec_Vec_to_list v ++ [x] in
  match Sumbool.sumbool_of_bool (fits_usize l) with
  | left H => Ok (exist _ l H)
  | right _ => Fail_ Failure
  end.

(*** [T]::get with a Range<usize> *)

Record core_ops_range_Range (T : Type) := mk_core_ops_range_Range {
  core_ops_range_Range_start : T;
  core_ops_range_Range_end_ : T;
}.
Arguments mk_core_ops_range_Range {_}.
Arguments core_ops_range_Range_start {_}.
Arguments core_ops_range_Range_end_ {_}.

(* The trait SliceIndex, only the method used. *)
Record core_slice_index_SliceIndex (Self T Output : Type) := mk_core_slice_index_SliceIndex {
  core_slice_index_SliceIndex_get : Self -> T -> result (option Output);
}.
Arguments mk_core_slice_index_SliceIndex {_ _ _}.
Arguments core_slice_index_SliceIndex_get {_ _ _}.

Lemma subslice_fits {T} (s : slice T) (a n : nat) :
  fits_usize (firstn n (skipn a (slice_to_list s))) = true.
Proof.
  destruct s as [l H]; unfold fits_usize in *; simpl.
  apply Z.leb_le in H. apply Z.leb_le. rewrite length_firstn, length_skipn. lia.
Qed.

(* Some exactly when start <= end <= len: the elements start, ..., end - 1. *)
Definition core_slice_index_SliceIndexRangeUsizeSlice_get {T}
  (r : core_ops_range_Range usize) (s : slice T) : result (option (slice T)) :=
  let a := to_Z r.(core_ops_range_Range_start) in
  let b := to_Z r.(core_ops_range_Range_end_) in
  if ((a <=? b) && (b <=? to_Z (slice_len s)))%Z
  then Ok (Some (exist _ _ (subslice_fits s (Z.to_nat a) (Z.to_nat (b - a)))))
  else Ok None.

Definition core_slice_index_SliceIndexRangeUsizeSliceInst (T : Type) :
  core_slice_index_SliceIndex (core_ops_range_Range usize) (slice T) (slice T) := {|
  core_slice_index_SliceIndex_get := core_slice_index_SliceIndexRangeUsizeSlice_get;
|}.

(*** [T]::get with a usize: Some exactly when i < len, the element i. The comparison comes first,
   as in std; so a large i is never turned into a nat. *)
Definition core_slice_index_SliceIndexUsizeSlice_get {T} (i : usize) (s : slice T) :
  result (option T) :=
  if (to_Z i <? to_Z (slice_len s))%Z
  then Ok (nth_error (slice_to_list s) (Z.to_nat (to_Z i)))
  else Ok None.

Definition core_slice_index_SliceIndexUsizeSliceInst (T : Type) :
  core_slice_index_SliceIndex usize (slice T) T := {|
  core_slice_index_SliceIndex_get := core_slice_index_SliceIndexUsizeSlice_get;
|}.

(* [T]::get: `index.get(self)`. *)
Definition core_slice_Slice_get {T Idx Output : Type}
  (inst : core_slice_index_SliceIndex Idx (slice T) Output) (s : slice T) (i : Idx) :
  result (option Output) := inst.(core_slice_index_SliceIndex_get) i s.

End Primitives.

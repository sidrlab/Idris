(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: the calls of std that only the mutants make, apart from the library lib/, which gen/
   uses. Not a module of its own: reviews/w12/reproduce.sh puts this text before the last line
   of a copy of lib/IdrisEvidenceCore_FunsExternal.v, because the generated code finds names
   only there and in Primitives. Nothing about gen/ rests on these definitions. *)

(* `<` *)
Definition scalar_ltb {ty} (x y : scalar ty) : bool := (to_Z x <? to_Z y)%Z.
Notation "x s< y" := (scalar_ltb x y) (at level 80) : Primitives_scope.

(* `+`: a panic on overflow, as in the dev profile. *)
Definition usize_add (x y : usize) : result usize := mk_scalar Usize (to_Z x + to_Z y).

(* usize::checked_add *)
Definition Usize_checked_add (x y : usize) : option usize :=
  match mk_scalar Usize (to_Z x + to_Z y) with
  | Ok z => Some z
  | Fail_ _ => None
  end.

(* u64::wrapping_add: the sum modulo 2^64. *)
Definition core_num_U64_wrapping_add (x y : u64) : result u64 :=
  mk_scalar U64 ((to_Z x + to_Z y) mod (u64_max + 1)).

(* u64::saturating_add: the sum, at most u64::MAX. *)
Definition core_num_U64_saturating_add (x y : u64) : result u64 :=
  mk_scalar U64 (Z.min u64_max (to_Z x + to_Z y)).

(* char::len_utf8 *)
Definition core_char_methods_Char_len_utf8 (c : char) : result usize :=
  let n := char_to_Z c in
  mk_scalar Usize (if n <? 0x80 then 1 else if n <? 0x800 then 2
    else if n <? 0x10000 then 3 else 4)%Z.

(* [T]::get with an index *)
Definition core_slice_index_SliceIndexUsizeSliceInst (T : Type) :
  core_slice_index_SliceIndex usize (slice T) T := {|
  core_slice_index_SliceIndex_get := fun i s =>
    Ok (nth_error (slice_to_list s) (Z.to_nat (to_Z i)));
|}.

(* `a[i]` of an array by a range: a panic when the range is not in it. *)
Record core_ops_index_Index (Self Idx Output : Type) := mk_core_ops_index_Index {
  core_ops_index_Index_index : Self -> Idx -> result Output;
}.
Arguments mk_core_ops_index_Index {_ _ _}.
Arguments core_ops_index_Index_index {_ _ _}.
Definition core_ops_index_IndexSliceInst {T Idx Output : Type}
  (inst : core_slice_index_SliceIndex Idx (slice T) Output) :
  core_ops_index_Index (slice T) Idx Output := {|
  core_ops_index_Index_index := fun s i =>
    o <- inst.(core_slice_index_SliceIndex_get) i s;
    match o with Some y => Ok y | None => Fail_ Failure end;
|}.
Lemma array_fits {T n} (a : array T n) : fits_usize (array_to_list a) = true.
Proof.
  destruct a as [l H]. unfold fits_usize. cbn. apply Z.eqb_eq in H. rewrite H.
  destruct n as [z B]. exact (proj2 (andb_prop _ _ B)).
Qed.
Definition core_array_Array_index {T Idx Output : Type} {n : usize}
  (inst : core_ops_index_Index (slice T) Idx Output) (a : array T n) (i : Idx) :
  result Output := inst.(core_ops_index_Index_index) (exist _ _ (array_fits a)) i.

(* <[T] as PartialEq<[U]>>::eq *)
Definition Slice_Insts_CoreCmpPartialEqSlice_eq {T U : Type}
  (cmpPartialEqInst : core_cmp_PartialEq_t T U) (a : slice T) (b : slice U) : result bool :=
  list_eq cmpPartialEqInst.(core_cmp_PartialEq_t_eq) (slice_to_list a) (slice_to_list b).

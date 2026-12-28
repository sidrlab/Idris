(* SPDX-License-Identifier: MPL-2.0 *)
(* W14: ../../lib of W12 and what admit_q needs besides: `==` of references and the order of
   u8 and of arrays. *)
(* W15: ../../admitq/lib of W14 and what gate_a needs besides: `==` of u64, char and bool. *)
(* The functions that gen/IdrisEvidenceCore_FunsExternal_Template.v leaves open, with the
   types stated there, and the instance core_cmp_PartialEqU8, which Aeneas takes for built in
   and does not list. Trusted, see ../LIBRARY.md. *)
Require Import Primitives.
Import Primitives.
From Stdlib Require Import List.
From Stdlib Require Import ZArith.
Import ListNotations.
Local Open Scope Primitives_scope.
Require Import IdrisEvidenceCore_Types.
Include IdrisEvidenceCore_Types.
Module IdrisEvidenceCore_FunsExternal.

(* Equality of the elements at the same places, from the first on, up to a difference. *)
Fixpoint list_eq {T U : Type} (eq : T -> U -> result bool) (l : list T) (m : list U) :
  result bool :=
  match l, m with
  | [], [] => Ok true
  | x :: l', y :: m' => b <- eq x y; if b then list_eq eq l' m' else Ok false
  | _, _ => Ok false
  end.

(* <[T; N] as PartialEq<[U; N]>>::eq *)
Definition Array_Insts_CoreCmpPartialEqArray_eq {T U : Type} {N : usize}
  (cmpPartialEqInst : core_cmp_PartialEq_t T U) (a : array T N) (b : array U N) :
  result bool :=
  list_eq cmpPartialEqInst.(core_cmp_PartialEq_t_eq) (array_to_list a) (array_to_list b).

(* <u8 as PartialEq>::eq *)
Definition U8_Insts_CoreCmpPartialEqU8_eq (x y : u8) : result bool := Ok (x s= y).
Definition core_cmp_PartialEqU8 : core_cmp_PartialEq_t u8 u8 := {|
  core_cmp_PartialEq_t_eq := U8_Insts_CoreCmpPartialEqU8_eq;
|}.

(* <u64 as PartialEq>::eq, <char as PartialEq>::eq, <bool as PartialEq>::eq *)
Definition U64_Insts_CoreCmpPartialEqU64_eq (x y : u64) : result bool := Ok (x s= y).
Definition core_cmp_PartialEqU64 : core_cmp_PartialEq_t u64 u64 := {|
  core_cmp_PartialEq_t_eq := U64_Insts_CoreCmpPartialEqU64_eq;
|}.
Definition Char_Insts_CoreCmpPartialEqChar_eq (x y : char) : result bool :=
  Ok (Z.eqb (char_to_Z x) (char_to_Z y)).
Definition Bool_Insts_CoreCmpPartialEqBool_eq (x y : bool) : result bool := Ok (Bool.eqb x y).

(* <&A as PartialEq<&B>>::eq: equality of the values referred to. *)
Definition Shared1A_Insts_CoreCmpPartialEqShared0B_eq {A B : Type}
  (partialEqInst : core_cmp_PartialEq_t A B) (x : A) (y : B) : result bool :=
  partialEqInst.(core_cmp_PartialEq_t_eq) x y.

(* <u8 as Ord>::cmp, <u8 as PartialOrd>::partial_cmp *)
Definition u8_cmp (x y : u8) : core_cmp_Ordering_t :=
  if x s< y then Core_cmp_Ordering_Less
  else if x s= y then Core_cmp_Ordering_Equal
  else Core_cmp_Ordering_Greater.
Definition U8_Insts_CoreCmpOrd_cmp (x y : u8) : result core_cmp_Ordering_t := Ok (u8_cmp x y).
Definition U8_Insts_CoreCmpPartialOrdU8_partial_cmp (x y : u8) :
  result (option core_cmp_Ordering_t) := Ok (Some (u8_cmp x y)).

(* The instance Ord for u8; Aeneas takes it for built in and does not list it.
   Eq::assert_fields_are_eq, a check for the compiler, has an empty body. *)
Definition core_cmp_PartialOrdU8 : core_cmp_PartialOrd_t u8 u8 := {|
  core_cmp_PartialOrd_tcore_cmp_PartialOrd_t_PartialEqInst := core_cmp_PartialEqU8;
  core_cmp_PartialOrd_t_partial_cmp := U8_Insts_CoreCmpPartialOrdU8_partial_cmp;
|}.
Definition core_cmp_EqU8 : core_cmp_Eq_t u8 := {|
  core_cmp_Eq_tcore_cmp_Eq_t_PartialEqInst := core_cmp_PartialEqU8;
  core_cmp_Eq_t_assert_fields_are_eq := fun _ => Ok tt;
|}.
Definition core_cmp_OrdU8 : core_cmp_Ord_t u8 := {|
  core_cmp_Ord_tcore_cmp_Ord_t_EqInst := core_cmp_EqU8;
  core_cmp_Ord_tcore_cmp_Ord_t_PartialOrdInst := core_cmp_PartialOrdU8;
  core_cmp_Ord_t_cmp := U8_Insts_CoreCmpOrd_cmp;
|}.

(* Lexicographic order: the first difference decides, then the length. *)
Fixpoint list_cmp {T : Type} (cmp : T -> T -> result core_cmp_Ordering_t) (l m : list T) :
  result core_cmp_Ordering_t :=
  match l, m with
  | [], [] => Ok Core_cmp_Ordering_Equal
  | [], _ => Ok Core_cmp_Ordering_Less
  | _, [] => Ok Core_cmp_Ordering_Greater
  | x :: l', y :: m' =>
      o <- cmp x y;
      match o with Core_cmp_Ordering_Equal => list_cmp cmp l' m' | _ => Ok o end
  end.

(* <[T; N] as Ord>::cmp *)
Definition Array_Insts_CoreCmpOrd_cmp {T : Type} {N : usize} (cmpOrdInst : core_cmp_Ord_t T)
  (a b : array T N) : result core_cmp_Ordering_t :=
  list_cmp cmpOrdInst.(core_cmp_Ord_t_cmp) (array_to_list a) (array_to_list b).

(* [T]::iter *)
Definition core_slice_Slice_iter {T : Type} (s : slice T) : result (core_slice_iter_Iter_t T) :=
  Ok (slice_to_list s).

(* <slice::Iter<T> as Iterator>::next *)
Definition core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next {T : Type}
  (it : core_slice_iter_Iter_t T) : result ((option T) * (core_slice_iter_Iter_t T)) :=
  match it with
  | [] => Ok (None, [])
  | x :: rest => Ok (Some x, rest)
  end.

End IdrisEvidenceCore_FunsExternal.

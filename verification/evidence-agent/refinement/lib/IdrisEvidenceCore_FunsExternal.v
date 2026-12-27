(* SPDX-License-Identifier: MPL-2.0 *)
(* The functions that gen/IdrisEvidenceCore_FunsExternal_Template.v leaves open, with the
   types stated there, and the instance core_cmp_PartialEqU8, which Aeneas takes for built in
   and does not list. Trusted, see ../LIBRARY.md. *)
Require Import Primitives.
Import Primitives.
From Stdlib Require Import List.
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

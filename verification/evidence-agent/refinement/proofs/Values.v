(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: values of the Rust types for the examples, written with their numbers. A builder
   returns a result, and `the` takes the value out of it only when there is one: a number out
   of range is a type error of the example, never a default value. *)
From Stdlib Require Import ZArith List Bool.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.

Definition is_ok {A} (r : result A) : Prop :=
  match r with Ok _ => True | Fail_ _ => False end.
Definition the {A} (r : result A) : is_ok r -> A :=
  match r with Ok x => fun _ => x | Fail_ _ => fun H => False_rect _ H end.

Fixpoint map_ok {A B} (f : A -> result B) (l : list A) : result (list B) :=
  match l with
  | [] => Ok []
  | x :: l' => y <- f x; m <- map_ok f l'; Ok (y :: m)
  end.

Definition mk_content {A} (f : A -> bool) (x : A) : result {a : A | f a = true} :=
  match Sumbool.sumbool_of_bool (f x) with
  | left H => Ok (exist _ x H)
  | right _ => Fail_ Failure
  end.
Definition mk_vec {T} (l : list T) : result (alloc_vec_Vec T) := mk_content fits_usize l.
Definition mk_text (l : list Z) : result (alloc_vec_Vec char) :=
  c <- map_ok (mk_content char_in_S) l; mk_vec c.
(* 32 bytes, the most significant one first. *)
Definition mk_digest (l : list Z) : result idris_core_Digest_t :=
  b <- map_ok (mk_scalar U8) l;
  mk_content (fun b => Z.of_nat (length b) =? to_Z 32%usize)%Z b.

(* The argument is a list of numbers, except for vec. *)
Abbreviation digest l := (the (mk_digest l%Z) I) (only parsing).
Abbreviation text l := (the (mk_text l%Z) I) (only parsing).
Abbreviation vec l := (the (mk_vec l) I) (only parsing).

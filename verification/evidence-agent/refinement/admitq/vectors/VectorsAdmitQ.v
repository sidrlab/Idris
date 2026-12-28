(* SPDX-License-Identifier: MPL-2.0 *)
(* Vectors for the additions to ../lib, in the form of ../../vectors/Vectors.v of W12: each line
   is `operation arguments = result`. ../build.sh compares the string printed here with
   vectors.txt, and vectors.rs recomputes every line with std. A line with "!" means that a
   value could not be built; Rust never prints it. *)
From Stdlib Require Import ZArith List String.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal.
Require Import Vectors.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope Primitives_scope.

Definition u64_pair (op : string) (f : u64 -> u64 -> string) : list string :=
  map (fun p => let (a, b) := p : Z * Z in
    line op [a; b] (with_int U64 a (fun x => with_int U64 b (f x)))) (pairs edges).
Definition u8_pair (op : string) (f : u8 -> u8 -> string) : list string :=
  map (fun p => let (a, b) := p : Z * Z in
    line op [a; b] (with_int U8 a (fun x => with_int U8 b (f x))))
  (pairs [0; 1; 127; 128; 255]).

Definition subs := u64_pair "checked_sub" (fun x y => show_option show_int (U64_checked_sub x y)).
Definition orders := (u64_pair "lt_u64" (fun x y => show_bool (x s< y)) ++
  u64_pair "gt_u64" (fun x y => show_bool (x s> y)))%list.
Definition constants :=
  [ line "u64_max" [] (show_int core_num_U64_MAX);
    line "literal_u8" [0] (show_int 0%u8);
    line "literal_u8" [15] (show_int 15%u8);
    line "literal_u8" [255] (show_int 255%u8) ].

(* Vec::new and n pushes of 0, 1, 4, 9, ...: the length and the elements. *)
Fixpoint pushes (l : list Z) (v : alloc_vec_Vec u64) : result (alloc_vec_Vec u64) :=
  match l with
  | [] => Ok v
  | z :: l' => x <- mk_scalar U64 z; v' <- alloc_vec_Vec_push v x; pushes l' v'
  end.
Definition vecs := map (fun n => line "vec_push" [Z.of_nat n] (show_result (fun v =>
    "len" ++ show_int (alloc_vec_Vec_len v) ++ " of" ++
    show_list (map to_Z (alloc_vec_Vec_to_list v)))
  (pushes (map (fun i => Z.of_nat i * Z.of_nat i) (seq 0 n)) (alloc_vec_Vec_new u64))))
  [0; 1; 2; 3; 4; 5; 40]%nat.
(* `&[]`: the length and the first call of next. *)
Definition empties := [ line "empty_slice" [] (let s := array_to_slice (Array_empty char) in
  "len" ++ show_int (slice_len s) ++ " " ++ show_result (nexts 1) (core_slice_Slice_iter s)) ].

Definition show_ordering (o : core_cmp_Ordering_t) : string :=
  match o with
  | Core_cmp_Ordering_Less => " less"
  | Core_cmp_Ordering_Equal => " equal"
  | Core_cmp_Ordering_Greater => " greater"
  end.
Definition byte_orders :=
  (u8_pair "cmp_u8" (fun x y => show_result show_ordering (U8_Insts_CoreCmpOrd_cmp x y)) ++
   u8_pair "partial_cmp_u8" (fun x y => show_result (show_option show_ordering)
     (U8_Insts_CoreCmpPartialOrdU8_partial_cmp x y)))%list.
(* Arrays 0, 1, ..., 31 with one byte replaced, as in "eq_array" of W12. Two arrays may differ
   at two places with opposite answers, so the first difference must decide. *)
Definition digest_pair (op : string) (f : idris_core_Digest_t -> idris_core_Digest_t -> string) :
  list string :=
  map (fun p => let '((i, v), (j, w)) := p in
    line op [i; v; j; w] (with_digest (byte_list i v) (fun a => with_digest (byte_list j w) (f a))))
  (pairs [(0, 0); (0, 255); (7, 6); (7, 8); (8, 127); (8, 128); (23, 255); (30, 0); (31, 0);
    (31, 255)]).
Definition array_orders := digest_pair "cmp_array" (fun a b =>
  show_result show_ordering (Array_Insts_CoreCmpOrd_cmp core_cmp_OrdU8 a b)).

(* `==` of references to two different places. *)
Definition ref_eqs :=
  (u8_pair "eq_ref_u8" (fun x y => show_result show_bool
     (Shared1A_Insts_CoreCmpPartialEqShared0B_eq core_cmp_PartialEqU8 x y)) ++
   digest_pair "eq_ref_array" (fun a b => show_result show_bool
     (Shared1A_Insts_CoreCmpPartialEqShared0B_eq
       {| core_cmp_PartialEq_t_eq := Array_Insts_CoreCmpPartialEqArray_eq core_cmp_PartialEqU8 |}
       a b)))%list.

Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in String.concat "" (map (fun l => l ++ nl) (subs ++ orders ++ constants ++
  vecs ++ empties ++ byte_orders ++ array_orders ++ ref_eqs)%list).

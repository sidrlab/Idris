(* SPDX-License-Identifier: MPL-2.0 *)
(* Vectors for the additions of W15 to ../lib, in the form of ../../vectors/Vectors.v of W12:
   each line is `operation arguments = result`. ../build.sh compares the string printed here
   with vectors.txt, and vectors.rs recomputes every line with std. A line with "!" means that
   a value could not be built; Rust never prints it. *)
From Stdlib Require Import ZArith List String.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal.
Require Import Vectors.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition with_char (z : Z) (f : char -> string) : string :=
  match mk_char z with Some c => f c | None => "!" end.

Definition u64_eqs := map (fun p => let (a, b) := p : Z * Z in
  line "eq_u64_trait" [a; b] (with_int U64 a (fun x => with_int U64 b (fun y =>
    show_result show_bool (core_cmp_PartialEqU64.(core_cmp_PartialEq_t_eq) x y)))))
  (pairs edges).
(* 65, 321 and 65601 are equal in the lowest byte, 65 and 65601 in the lowest 16 bits. *)
Definition char_eqs := map (fun p => let (a, b) := p : Z * Z in
  line "eq_char" [a; b] (with_char a (fun x => with_char b (fun y =>
    show_result show_bool (Char_Insts_CoreCmpPartialEqChar_eq x y)))))
  (pairs [0; 65; 97; 321; 0xD7FF; 0xE000; 65601; 0x10FFFF]).
Definition bool_eqs := map (fun p => let (a, b) := p : bool * bool in
  line "eq_bool" [if a then 1 else 0; if b then 1 else 0]
    (show_result show_bool (Bool_Insts_CoreCmpPartialEqBool_eq a b)))
  (pairs [false; true]).
(* The first argument is the length of the prefix of `text`, the second the index. *)
Definition index_gets := map (fun p => let (n, i) := p : nat * Z in
  line "get_index" [Z.of_nat n; i] (with_vec (firstn n text) (fun v =>
    with_int Usize i (fun x => show_result (show_option (fun c => show_chars [c]))
      (core_slice_Slice_get (core_slice_index_SliceIndexUsizeSliceInst char)
        (alloc_vec_Vec_deref v) x)))))
  (list_prod prefixes [0; 1; 2; 3; 4; 5; 2^32; 2^32 + 1; 2^63; 2^64 - 1]).

Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in String.concat "" (map (fun l => l ++ nl) (u64_eqs ++ char_eqs ++ bool_eqs ++
  index_gets)%list).

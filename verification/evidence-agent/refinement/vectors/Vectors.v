(* SPDX-License-Identifier: MPL-2.0 *)
(* Vectors for the definitions of ../lib and for the translated bodies of std in ../gen: each
   line is `operation arguments = result`. ../build.sh stores the string printed here as
   vectors.txt, and vectors.rs recomputes every line with std. A line with "!" means that a
   value could not be built; Rust never prints it. *)
From Stdlib Require Import ZArith List String Decimal DecimalString DecimalZ.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition show (z : Z) : string := NilZero.string_of_int (Z.to_int z).
Definition show_list (l : list Z) : string := String.concat "" (map (fun z => " " ++ show z) l).
Definition show_bool (b : bool) : string := if b then "true" else "false".
Definition show_result {A} (f : A -> string) (r : result A) : string :=
  match r with Ok x => f x | Fail_ _ => "fail" end.
Definition show_option {A} (f : A -> string) (o : option A) : string :=
  match o with Some x => "some" ++ f x | None => "none" end.
Definition show_int {ty} (x : scalar ty) : string := " " ++ show (to_Z x).
Definition line (op : string) (args : list Z) (r : string) : string :=
  op ++ show_list args ++ " = " ++ r.

Definition with_int (ty : scalar_ty) (z : Z) (f : scalar ty -> string) : string :=
  match mk_scalar ty z with Ok x => f x | Fail_ _ => "!" end.
Definition mk_char (z : Z) : option char :=
  match Sumbool.sumbool_of_bool (char_in_S z) with
  | left H => Some (exist _ z H)
  | right _ => None
  end.
Definition with_vec {T} (l : list T) (f : alloc_vec_Vec T -> string) : string :=
  match Sumbool.sumbool_of_bool (fits_usize l) with
  | left H => f (exist _ l H)
  | right _ => "!"
  end.
Fixpoint chars (l : list Z) : list char :=
  match l with
  | [] => []
  | z :: l' => match mk_char z with Some c => c :: chars l' | None => [] end
  end.
Definition show_chars (l : list char) : string := show_list (map char_to_Z l).

Definition edges : list Z :=
  [0; 1; 2; 255; 256; 2^32 - 1; 2^32; 2^32 + 1; 2^63 - 1; 2^63; 2^64 - 2; 2^64 - 1].
Definition pairs {A} (l : list A) : list (A * A) := list_prod l l.

Definition adds := map (fun p => let (a, b) := p : Z * Z in
  line "checked_add" [a; b] (with_int U64 a (fun x => with_int U64 b (fun y =>
    show_option show_int (U64_checked_add x y))))) (pairs edges).
Definition casts := flat_map (fun a =>
  [ line "u64_as_usize" [a] (with_int U64 a (fun x =>
      show_result show_int (scalar_cast U64 Usize x)));
    line "usize_as_u64" [a] (with_int Usize a (fun x =>
      show_result show_int (scalar_cast Usize U64 x)));
    line "usize_try_from" [a] (with_int U64 a (fun x =>
      show_result (fun r => match r with
        | Core_result_Result_Ok y => "ok" ++ show_int y
        | Core_result_Result_Err _ => "err"
        end) (Usize_Insts_CoreConvertTryFromU64TryFromIntError_try_from x))) ]) edges.
Definition compares := flat_map (fun p => let (a, b) := p : Z * Z in
  [ line "le_u64" [a; b] (with_int U64 a (fun x => with_int U64 b (fun y =>
      show_bool (scalar_leb x y))));
    line "eq_u64" [a; b] (with_int U64 a (fun x => with_int U64 b (fun y =>
      show_bool (scalar_eqb x y)))) ]) (pairs edges).
Definition then_somes := map (fun b : bool =>
  line "then_some" [if b then 1 else 0; 7] (with_int U64 7 (fun x =>
    show_result (show_option show_int) (core_bool_Bool_then_some b x)))) [false; true].

(* 0 and the edges of the ranges that a byte, UTF-8 and UTF-16 distinguish. *)
Definition char_tests := map (fun z => line "char" [z] (show_option
    (fun c => " " ++ show (char_to_Z c)) (mk_char z)))
  [0; 0x41; 0x7F; 0x80; 0xFF; 0x100; 0x628; 0x64E; 0x7FF; 0x800; 0xD7FF; 0xD800; 0xDBFF;
   0xDC00; 0xDFFF; 0xE000; 0xFFFF; 0x10000; 0x1F600; 0x10FFFF; 0x110000; 0x110041; 2^32 - 1].

(* A text with 2-, 1-, 3- and 4-byte scalars and its prefixes; the first argument is the
   length of the prefix. *)
Definition text : list char := chars [233; 65; 8364; 128512].
Definition prefixes : list nat := [0; 1; 3; 4]%nat.
Definition lens := map (fun n => line "deref_len" [Z.of_nat n]
  (with_vec (firstn n text) (fun v => show (to_Z (slice_len (alloc_vec_Vec_deref v)))))) prefixes.
(* n + 2 calls of next, so also two calls after the last element. *)
Fixpoint nexts (k : nat) (it : core_slice_iter_Iter_t char) : string :=
  match k with
  | O => ""
  | S k' =>
    match core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next it with
    | Ok (Some c, it') => " " ++ show (char_to_Z c) ++ nexts k' it'
    | Ok (None, it') => " none" ++ nexts k' it'
    | Fail_ _ => " fail"
    end
  end.
Definition iters := map (fun n => line "deref_iter" [Z.of_nat n]
  (with_vec (firstn n text) (fun v => "next" ++
    show_result (nexts (n + 2)) (core_slice_Slice_iter (alloc_vec_Vec_deref v))))) prefixes.
Definition gets := flat_map (fun n => map (fun p => let (a, b) := p : Z * Z in
  line "get" [Z.of_nat n; a; b] (with_vec (firstn n text) (fun v =>
    with_int Usize a (fun x => with_int Usize b (fun y =>
      show_result (show_option (fun s => show_chars (slice_to_list s)))
        (core_slice_Slice_get (core_slice_index_SliceIndexRangeUsizeSliceInst char)
          (alloc_vec_Vec_deref v) (mk_core_ops_range_Range x y)))))))
  (pairs [0; 1; 2; 3; 4; 5; 2^32; 2^32 + 1; 2^64 - 1])) [0; 1; 4]%nat.

(* Arrays 0, 1, ..., 31 with one byte replaced: the arguments are place and value twice. *)
Definition byte_list (at_ v : Z) : list Z :=
  map (fun i => if Z.of_nat i =? at_ then v else Z.of_nat i) (seq 0 32).
Fixpoint bytes (l : list Z) : list u8 :=
  match l with
  | [] => []
  | z :: l' => match mk_scalar U8 z with Ok b => b :: bytes l' | Fail_ _ => [] end
  end.
Definition with_digest (l : list Z) (f : idris_core_Digest_t -> string) : string :=
  match Sumbool.sumbool_of_bool (Z.of_nat (List.length (bytes l)) =? to_Z 32%usize) with
  | left H => f (exist _ (bytes l) H)
  | right _ => "!"
  end.
Definition array_eqs := map (fun p => let '((i, v), (j, w)) := p in
  line "eq_array" [i; v; j; w] (with_digest (byte_list i v) (fun a =>
    with_digest (byte_list j w) (fun b => show_result show_bool
      (Array_Insts_CoreCmpPartialEqArray_eq core_cmp_PartialEqU8 a b)))))
  (pairs [(0, 0); (0, 255); (7, 8); (8, 0); (23, 255); (24, 255); (31, 0); (31, 255)]).
Definition byte_eqs := map (fun p => let (a, b) := p : Z * Z in
  line "eq_u8" [a; b] (with_int U8 a (fun x => with_int U8 b (fun y =>
    show_result show_bool (U8_Insts_CoreCmpPartialEqU8_eq x y)))))
  (pairs [0; 1; 127; 128; 255]).

Definition nl : string := String (Ascii.ascii_of_nat 10) EmptyString.
Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in String.concat "" (map (fun l => l ++ nl) (adds ++ casts ++ compares ++
  then_somes ++ char_tests ++ lens ++ iters ++ gets ++ array_eqs ++ byte_eqs)%list).

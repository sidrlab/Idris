(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: span_slice of gen/ computed on the cases of docs/specs/evidence-core.md, "Проверки",
   with the values of crates/evidence-core/tests/slice.rs. The expected scalars are written
   out from A1-r5 §1: take len (drop off x) when off + len <= |x|, and None otherwise. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require TextAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Funs.
Require Import Values.
Local Open Scope Z_scope.

(* Numbers in, numbers out. An argument out of its range gives Fail_, which no example
   expects. *)
Definition slice_of (x : list Z) (off len : Z) : result (option (list Z)) :=
  v <- mk_text x; o <- mk_scalar U64 off; l <- mk_scalar U64 len;
  r <- span_slice (alloc_vec_Vec_deref v) o l;
  Ok (option_map (fun y => map char_to_Z (slice_to_list y)) r).

(* é A B € 😀: scalars of 2, 1, 1, 3 and 4 bytes in UTF-8. *)
Definition mixed : list Z := [233; 65; 66; 8364; 128512].
Definition ab : list Z := [65; 66].

Example whole_text_is_its_own_slice :
  slice_of mixed 0 5 = Ok (Some [233; 65; 66; 8364; 128512]).
Proof. reflexivity. Qed.

Example first_and_last_scalars_are_sliced :
  slice_of mixed 0 1 = Ok (Some [233]) /\ slice_of mixed 4 1 = Ok (Some [128512]).
Proof. split; reflexivity. Qed.

(* Byte 2 of éAB is A. *)
Example offset_and_length_count_scalars_not_bytes :
  slice_of [233; 65; 66] 2 1 = Ok (Some [66]) /\
  slice_of mixed 1 3 = Ok (Some [65; 66; 8364]) /\
  slice_of mixed 3 2 = Ok (Some [8364; 128512]).
Proof. repeat split; reflexivity. Qed.

(* Beh, fatha, teh. A span that cuts the cluster is refused by QS3, not here. *)
Example combining_mark_is_a_scalar_of_its_own :
  slice_of [0x628; 0x64E; 0x62A] 0 2 = Ok (Some [0x628; 0x64E]) /\
  slice_of [0x628; 0x64E; 0x62A] 1 1 = Ok (Some [0x64E]).
Proof. split; reflexivity. Qed.

Example span_past_the_end_is_none_and_not_shortened :
  slice_of ab 1 2 = Ok None /\ slice_of ab 0 3 = Ok None /\ slice_of ab 2 1 = Ok None /\
  slice_of ab 3 1 = Ok None /\ slice_of [] 0 1 = Ok None.
Proof. repeat split; reflexivity. Qed.
(* The slice of the model is total and gives B for the first of these spans, so S1 can claim
   the equality only under off + len <= |x|. *)
Example the_model_shortens_the_same_span : TextAlg.slice [65; 66]%nat 1 2 = [66]%nat.
Proof. reflexivity. Qed.

Example zero_length_gives_the_empty_slice_up_to_the_end_of_the_text :
  slice_of ab 0 0 = Ok (Some []) /\ slice_of ab 2 0 = Ok (Some []) /\
  slice_of [] 0 0 = Ok (Some []) /\ slice_of ab 3 0 = Ok None.
Proof. repeat split; reflexivity. Qed.

(* In u64 the second sum wraps to 1. *)
Example sums_beyond_u64_are_none :
  slice_of ab u64_max 1 = Ok None /\ slice_of ab 2 u64_max = Ok None /\
  slice_of ab u64_max u64_max = Ok None.
Proof. repeat split; reflexivity. Qed.

(* The low 32 bits of these spans are (0, 1), (0, 1) and (1, 0). *)
Example spans_are_not_narrowed_to_32_bits :
  slice_of ab (2 ^ 32) 1 = Ok None /\ slice_of ab 0 (2 ^ 32 + 1) = Ok None /\
  slice_of ab (2 ^ 32 + 1) 0 = Ok None.
Proof. repeat split; reflexivity. Qed.

(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: span_quote_end of gen/ computed on the cases of docs/specs/evidence-core.md,
   "Проверки", with the numbers of crates/evidence-core/tests/quote_end.rs. The expected
   results are written out from QS2 of A1-r5: off + len when 0 < len and off + len <= n, the
   sum taken in the natural numbers, and None otherwise. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Funs.
Require Import Values.
Local Open Scope Z_scope.

(* Numbers in, a number out. An argument out of its range gives Fail_, which no example
   expects. *)
Definition quote_end (off len n : Z) : result (option Z) :=
  o <- mk_scalar U64 off; l <- mk_scalar U64 len; m <- mk_scalar Usize n;
  r <- span_quote_end o l m; Ok (option_map to_Z r).

Definition u32_max : Z := 2 ^ 32 - 1.

Example empty_text_has_no_quotable_span :
  quote_end 0 0 0 = Ok None /\ quote_end 0 1 0 = Ok None /\ quote_end 1 0 0 = Ok None.
Proof. repeat split; reflexivity. Qed.

Example zero_length_is_refused_at_every_offset :
  map_ok (fun off => quote_end off 0 5) [0; 1; 4; 5; 6; u64_max] =
    Ok [None; None; None; None; None; None].
Proof. reflexivity. Qed.

Example span_may_end_exactly_at_the_end_of_the_text :
  quote_end 0 5 5 = Ok (Some 5) /\ quote_end 2 3 5 = Ok (Some 5) /\
  quote_end 4 1 5 = Ok (Some 5).
Proof. repeat split; reflexivity. Qed.

Example span_one_scalar_past_the_end_is_refused :
  quote_end 0 6 5 = Ok None /\ quote_end 2 4 5 = Ok None /\ quote_end 4 2 5 = Ok None.
Proof. repeat split; reflexivity. Qed.

Example offset_at_the_end_of_the_text_is_refused : quote_end 5 1 5 = Ok None.
Proof. reflexivity. Qed.

(* Every off and len from 0 to 5; a triple is off, len and the end. *)
Example a_text_of_three_scalars_has_exactly_six_quotable_spans :
  (ends <- map_ok (fun p => let (off, len) := p : Z * Z in
      r <- quote_end off len 3;
      Ok (match r with Some e => [(off, len, e)] | None => [] end))
    (list_prod [0; 1; 2; 3; 4; 5] [0; 1; 2; 3; 4; 5]);
   Ok (concat ends)) =
  Ok [(0, 1, 1); (0, 2, 2); (0, 3, 3); (1, 1, 2); (1, 2, 3); (2, 1, 3)].
Proof. reflexivity. Qed.

(* In u64 these sums wrap to 0, 1, 3 and 2^64 - 2. *)
Example sum_beyond_u64_is_refused_and_does_not_wrap :
  quote_end u64_max 1 5 = Ok None /\ quote_end u64_max 2 5 = Ok None /\
  quote_end 4 u64_max 5 = Ok None /\ quote_end u64_max u64_max usize_max = Ok None.
Proof. repeat split; reflexivity. Qed.

(* A saturated sum is 2^64 - 1, not greater than this n. *)
Example sum_beyond_u64_is_refused_for_the_longest_text_and_does_not_saturate :
  quote_end u64_max 1 usize_max = Ok None /\ quote_end 1 u64_max usize_max = Ok None.
Proof. split; reflexivity. Qed.

(* The low 32 bits of off, of len and of the sum would fit into n = 1. *)
Example numbers_are_not_narrowed_to_32_bits :
  quote_end (2 ^ 32) 1 1 = Ok None /\ quote_end 0 (2 ^ 32 + 1) 1 = Ok None /\
  quote_end u32_max 2 1 = Ok None.
Proof. repeat split; reflexivity. Qed.

(* The low 32 bits of n = 2^32 are 0. *)
Example long_texts_keep_their_full_length :
  quote_end 0 1 (2 ^ 32) = Ok (Some 1) /\
  quote_end (2 ^ 32) 1 (2 ^ 32 + 1) = Ok (Some (2 ^ 32 + 1)) /\
  quote_end (u64_max - 1) 1 usize_max = Ok (Some u64_max).
Proof. repeat split; reflexivity. Qed.

(* Beh with fatha is one cluster of two scalars. Its half is refused by QS3, not here. *)
Definition beh_fatha : slice char := alloc_vec_Vec_deref (text [0x628; 0x64E]).
Example span_that_cuts_a_grapheme_cluster_passes_this_step :
  quote_end 0 1 (to_Z (slice_len beh_fatha)) = Ok (Some 1) /\
  quote_end 1 1 (to_Z (slice_len beh_fatha)) = Ok (Some 2).
Proof. split; reflexivity. Qed.

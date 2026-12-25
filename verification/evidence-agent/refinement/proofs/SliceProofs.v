(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: proofs of the goals S of Goals.v about span_slice of gen/.
   As in QuoteEndProofs.v, the whole argument about the translated function is inside S1; S2
   follows from S1 and the accepted lemmas about the slice of the model. *)
From Stdlib Require Import ZArith List Lia.
From Idris Require TextAlg TextRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs QuoteEndProofs.

(* Only here the proofs need that usize has not less than 64 bits: usize::try_from(u64) of the
   translation is a cast, and it must not fail. *)
Lemma u64_max_usize : (scalar_max U64 <= scalar_max Usize)%Z.
Proof. change (u64_max <= usize_max)%Z. rewrite R3_holds. discriminate. Qed.

Lemma absT_length (x : slice char) : length (absT x) = length (slice_to_list x).
Proof. apply length_map. Qed.

(* A branch that returns None: the span ends beyond the text in it. *)
Local Ltac refused :=
  exists None; split; [reflexivity|]; split; [|discriminate];
  split; [intros [y H]; discriminate H|lia].

Theorem S1_holds : S1.
Proof.
  intros x off len. unfold span_slice, num.
  pose proof (to_Z_bounds off) as Off. pose proof (to_Z_bounds len) as Len.
  pose proof (to_Z_bounds (slice_len x)) as N.
  change (to_Z (slice_len x)) with (Z.of_nat (length (slice_to_list x))) in N.
  change (scalar_max Usize) with usize_max in N. pose proof usize_max_u64 as W.
  pose proof (checked_add_spec off len) as Sum.
  destruct (U64_checked_add off len) as [s|]; cbn.
  - unfold Usize_Insts_CoreConvertTryFromU64TryFromIntError_try_from.
    destruct (widening_cast (tgt := Usize) s u64_max_usize) as (b & -> & B). cbn.
    destruct (widening_cast (tgt := Usize) off u64_max_usize) as (a & -> & A). cbn.
    unfold core_slice_index_SliceIndexRangeUsizeSlice_get. cbn.
    destruct (Z.leb_spec (to_Z a) (to_Z b)) as [L|L]; [|lia]. cbn.
    destruct (Z.leb_spec (to_Z b) (Z.of_nat (length (slice_to_list x)))) as [E|E].
    + (* The span ends in the text. *)
      eexists. split; [reflexivity|]. split.
      * split; [lia|]. intros _. eexists. reflexivity.
      * intros y H. injection H as <-. unfold absT, TextAlg.slice. cbn.
        rewrite skipn_map, firstn_map. do 2 f_equal; [lia|]. f_equal. lia.
    + (* It ends beyond the text. *)
      refused.
  - (* The sum does not fit into u64, so it is greater than the length of the text. *)
    refused.
Qed.

Theorem S2_holds : S2.
Proof.
  intros x off len y H. destruct (S1_holds x off len) as (r & R & C & V).
  rewrite H in R. injection R as <-. specialize (V y eq_refl).
  assert (I : num off + num len <= length (absT x))
    by (rewrite absT_length; apply C; exists y; reflexivity).
  destruct (TextRefl.L2_2 _ _ _ I) as (Length & _ & Valid). split; [|split].
  - rewrite <- absT_length, V. exact Length.
  - (* The scalars themselves are equal, because equal images have equal scalars. *)
    assert (E : slice_to_list y = TextAlg.slice (slice_to_list x) (num off) (num len)).
    { apply (map_inj _ char_inj). change (absT y = map (fun c => Z.to_nat (char_to_Z c))
        (TextAlg.slice (slice_to_list x) (num off) (num len))).
      rewrite V. unfold TextAlg.slice, absT. rewrite skipn_map, firstn_map. reflexivity. }
    intros i L. rewrite E. apply TextRefl.slice_index. exact L.
  - rewrite V. apply Valid, R2_valid_holds.
Qed.

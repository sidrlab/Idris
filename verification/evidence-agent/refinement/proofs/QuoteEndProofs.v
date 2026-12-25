(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: proofs of the goals Q of Goals.v about span_quote_end of gen/.
   As in LookupProofs.v, the whole argument about the translated function is inside Q1, and
   the lemmas before it speak only of the library. *)
From Stdlib Require Import ZArith Bool PeanoNat Lia.
From Idris Require Types AdmissibleA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs.

(* The value of mk_scalar, and what a failure says about the number. *)
Lemma mk_scalar_spec ty z :
  match mk_scalar ty z with
  | Ok x => to_Z x = z
  | Fail_ _ => (z < 0 \/ scalar_max ty < z)%Z
  end.
Proof.
  unfold mk_scalar. destruct (Sumbool.sumbool_of_bool _) as [H|H]; [reflexivity|].
  apply andb_false_iff in H. rewrite !Z.leb_gt in H. exact H.
Qed.

(* The sum of the natural numbers, or None when it is greater than every u64. *)
Lemma checked_add_spec (x y : u64) :
  match U64_checked_add x y with
  | Some z => to_Z z = (to_Z x + to_Z y)%Z
  | None => (u64_max < to_Z x + to_Z y)%Z
  end.
Proof.
  pose proof (to_Z_bounds x) as X. pose proof (to_Z_bounds y) as Y.
  pose proof (mk_scalar_spec U64 (to_Z x + to_Z y)) as M. unfold U64_checked_add.
  destruct (mk_scalar U64 (to_Z x + to_Z y)) as [z|e]; [exact M|].
  change (scalar_max U64) with u64_max in M. lia.
Qed.

(* `as` to a type that is not narrower returns and keeps the number. *)
Lemma widening_cast {src tgt} (x : scalar src) : (scalar_max src <= scalar_max tgt)%Z ->
  exists y, scalar_cast src tgt x = Ok y /\ to_Z y = to_Z x.
Proof.
  intro W. pose proof (to_Z_bounds x) as X. pose proof (mk_scalar_spec tgt (to_Z x)) as M.
  unfold scalar_cast. destruct (mk_scalar tgt (to_Z x)) as [y|e]; [|lia].
  exists y. split; [reflexivity|exact M].
Qed.

(* A branch that returns None: the condition of QS2 is false in it. *)
Local Ltac refused :=
  exists None; split; [reflexivity|]; split; [|discriminate];
  split; [intros [e H]; discriminate H|lia].

Theorem Q1_holds : Q1.
Proof.
  intros off len n. unfold span_quote_end, num.
  pose proof (to_Z_bounds off) as Off. pose proof (to_Z_bounds len) as Len.
  pose proof (to_Z_bounds n) as N. change (scalar_max Usize) with usize_max in N.
  pose proof usize_max_u64 as W.
  destruct (scalar_eqb len 0%u64) eqn:E.
  - (* len = 0 *)
    apply Z.eqb_eq in E. change (to_Z 0%u64) with 0%Z in E. refused.
  - apply Z.eqb_neq in E. change (to_Z 0%u64) with 0%Z in E.
    pose proof (checked_add_spec off len) as Sum.
    destruct (U64_checked_add off len) as [s|]; cbn.
    + destruct (widening_cast (tgt := U64) n W) as (m & -> & M). cbn. unfold scalar_leb.
      destruct (Z.leb_spec (to_Z s) (to_Z m)) as [L|L]; cbn.
      * (* The span ends in the text. *)
        exists (Some s). split; [reflexivity|]. split.
        -- split; [lia|]. intros _. exists s. reflexivity.
        -- intros e H. injection H as <-. lia.
      * (* It ends beyond the text. *)
        refused.
    + (* The sum does not fit into u64, so it is greater than n. *)
      refused.
Qed.

Theorem Q2_admissible_holds : Q2_admissible.
Proof.
  intros off len n e r N H. destruct (Q1_holds off len n) as (r' & R & C & _).
  rewrite H in R. injection R as <-. rewrite N in C.
  change (AdmissibleA.AQ2 e (num off) (num len)) with
    (0 < num len /\ num off + num len <= length (Types.txt e)).
  rewrite <- C. destruct r as [s|].
  - split; [intros _; exists s; reflexivity|discriminate].
  - split; [intro F; destruct (F eq_refl)|intros [s F]; discriminate F].
Qed.

(* The gate tests the negation of AQ2. *)
Theorem Q2_gate_holds : Q2_gate.
Proof.
  intros off len n e r N H. rewrite orb_true_iff, Nat.eqb_eq, Nat.ltb_lt.
  destruct (Q2_admissible_holds off len n e r N H) as [Found Given].
  unfold AdmissibleA.AQ2 in Found, Given. destruct r as [s|].
  - split; [discriminate|]. pose proof (Found ltac:(discriminate)). lia.
  - split; [intros _|reflexivity].
    assert (~ (1 <= num len /\ num off + num len <= length (Types.txt e))) as F
      by (intro F; exact (Given F eq_refl)).
    lia.
Qed.

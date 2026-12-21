(* W13, T4r. A chain need only decide rows at reachable prefixes.
   These proof abbreviations expand in the audited statements. *)
From Stdlib Require Import Arith Lia.
From Idris Require Import W2Types FirstFailureSpec.

Module PrefixNotations.
Notation "'RowCases' r" :=
  (((exists! v, row_pass r v) /\ (forall why, ~ row_fail r why)) \/
   ((exists! why, row_fail r why) /\ (forall v, ~ row_pass r v)))
  (at level 10, r at level 9).
Notation "'Determinate' C" :=
  (forall k w, k < row_count C -> Prefix C k w -> RowCases (row_at C k w))
  (at level 10, C at level 9).
End PrefixNotations.
Import PrefixNotations.

Lemma prefix_step : forall C k w v,
  k < row_count C -> Prefix C k w -> Pass C k w v -> Prefix C (S k) v.
Proof. intros C k w v B P H. split; [exact B|now exists w]. Qed.

Lemma first_at : forall C k w why,
  k < row_count C -> Prefix C k w -> Fail C k w why -> First C why.
Proof. intros C k w why B P H. exists k. split; [exact B|now exists w]. Qed.

Section PrefixFacts.
Context (C : Chain) (rows : Determinate C).

(* Values are unique. No comparison of proofs or of authorising rules. *)
Lemma prefix_unique : forall k w v, Prefix C k w -> Prefix C k v -> w = v.
Proof.
  induction k as [|k IH]; intros w v P Q.
  - cbn [Prefix] in P, Q. congruence.
  - destruct P as (B & x & X & A), Q as (_ & y & Y & D).
    pose proof (IH x y X Y) as E. subst y.
    destruct (rows k x B X) as [[(z & _ & U) _]|[_ N]].
    + rewrite <- (U w A). exact (U v D).
    + contradiction (N w A).
Qed.

Lemma fail_stops : forall k w why,
  Prefix C k w -> Fail C k w why ->
  forall j v, k < j -> ~ Prefix C j v.
Proof.
  intros k w why P F j. induction j as [|j IH]; intros v LT Q; [lia|].
  destruct Q as (B & x & X & A).
  destruct (Nat.eq_dec k j) as [->|NE].
  - pose proof (prefix_unique j w x P X) as E. subst x.
    destruct (rows j w B P) as [[_ N]|[_ N]].
    + exact (N why F).
    + exact (N v A).
  - apply (IH x); [lia|exact X].
Qed.

Lemma first_unique : forall a b, First C a -> First C b -> a = b.
Proof.
  intros a b (k & B & w & P & F) (j & D & v & Q & H).
  destruct (Nat.lt_trichotomy k j) as [L|[E|L]].
  - contradiction (fail_stops k w a P F j v L Q).
  - subst j. pose proof (prefix_unique k w v P Q) as EQ. subst v.
    destruct (rows k w B P) as [[_ N]|[(z & _ & U) _]].
    + contradiction (N a F).
    + rewrite <- (U a F). exact (U b H).
  - contradiction (fail_stops j v b Q H k w L P).
Qed.

Lemma success_no_first : Success C -> forall why, ~ First C why.
Proof.
  intros [v Q] why (k & B & w & P & F).
  exact (fail_stops k w why P F _ v B Q).
Qed.

Theorem chain_outcome :
  (Success C /\ forall why, ~ First C why) \/
  (~ Success C /\ exists! why, First C why).
Proof.
  assert (reach : forall k, k <= row_count C ->
    (exists w, Prefix C k w) \/ (exists why, First C why)).
  { induction k as [|k IH]; intro B.
    - left. now exists Start.
    - destruct (IH (Nat.lt_le_incl _ _ B)) as [[w P]|H]; [|now right].
      destruct (rows k w B P) as [[(v & A & _) _]|[(why & F & _) _]].
      + left. exists v. exact (prefix_step C k w v B P A).
      + right. exists why. exact (first_at C k w why B P F). }
  destruct (reach _ (Nat.le_refl _)) as [SUC|[why F]].
  - left. exact (conj SUC (success_no_first SUC)).
  - right. split; [intro SUC; exact (success_no_first SUC why F)|].
    exists why. split; [exact F|]. intros b. apply first_unique. exact F.
Qed.
End PrefixFacts.

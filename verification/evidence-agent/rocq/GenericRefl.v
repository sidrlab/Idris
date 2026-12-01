From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import GenericSpec GenericAlg.
Import ListNotations.
Section RelationalProofs.
Context {A : Type} (R : A -> A -> Prop).
Context (R_irrefl : forall x, ~ R x x).
Context (R_trans : forall x y z, R x y -> R y z -> R x z).
Inductive Strong : list A -> Prop :=
| Strong_nil : Strong []
| Strong_cons : forall x xs, Forall (R x) xs -> Strong xs -> Strong (x :: xs).
Lemma strong_adjacent : forall l, Strong l -> StrictlySorted R l.
Proof.
  intros l H; induction H as [|x xs Hx Hs IH].
  - exact I.
  - destruct xs as [|y ys]; simpl in *; auto.
    inversion Hx; subst; auto.
Qed.
Lemma adjacent_strong : forall l, StrictlySorted R l -> Strong l.
Proof.
  induction l as [|x xs IH]; intro H.
  - constructor.
  - destruct xs as [|y ys].
    + constructor; constructor.
    + simpl in H. destruct H as [Hxy Htail].
      specialize (IH Htail). constructor; [|exact IH].
      constructor; [exact Hxy|].
      inversion IH as [|? ? Hy ?]; subst.
      apply Forall_forall. intros z Hz.
      apply (R_trans x y z Hxy).
      exact (proj1 (@Forall_forall A (R y) ys) Hy z Hz).
Qed.
Lemma strong_unique : forall l m, Strong l -> Strong m ->
  (forall z, In z l <-> In z m) -> l = m.
Proof.
  induction l as [|x xs IH]; intros m Hl Hm Hset.
  - destruct m as [|y ys]; auto.
    exfalso. specialize (Hset y). simpl in Hset. intuition.
  - destruct m as [|y ys].
    + exfalso. specialize (Hset x). simpl in Hset. intuition.
    + inversion Hl as [|? ? Hx Hxs]; subst.
      inversion Hm as [|? ? Hy Hys]; subst.
      assert (Heq : x = y).
      { assert (Hxmem : In x (y :: ys)) by (apply Hset; simpl; auto).
        assert (Hymem : In y (x :: xs)) by (apply Hset; simpl; auto).
        simpl in Hxmem, Hymem.
        destruct Hxmem as [H|H]; [congruence|].
        destruct Hymem as [K|K]; [congruence|].
        rewrite Forall_forall in Hy.
        rewrite Forall_forall in Hx.
        exfalso. apply (R_irrefl x).
        eapply R_trans; eauto. }
      subst y. f_equal. apply IH; try assumption.
      intro z. specialize (Hset z). simpl in Hset.
      assert (Hnx : ~ In x xs).
      { intro H. rewrite Forall_forall in Hx.
        exact (R_irrefl x (Hx x H)). }
      assert (Hny : ~ In x ys).
      { intro H. rewrite Forall_forall in Hy.
        exact (R_irrefl x (Hy x H)). }
      split; intro H.
      * assert (J : x = z \/ In z ys) by (apply Hset; auto).
        destruct J as [->|J]; [contradiction|exact J].
      * assert (J : x = z \/ In z xs) by (apply Hset; auto).
        destruct J as [->|J]; [contradiction|exact J].
Qed.
Theorem LG_2 : forall l m P, CanonSet R l P -> CanonSet R m P -> l = m.
Proof.
  intros l m P [Hl Hlp] [Hm Hmp].
  apply strong_unique; try now apply adjacent_strong.
  intro z. rewrite Hlp, Hmp. reflexivity.
Qed.
End RelationalProofs.

Section AlgorithmicProofs.
Context {A : Type} (O : StrictOrder A).
Local Notation R := (order_lt O).
Lemma insert_uniq_in : forall x l z,
  In z (insert_uniq O x l) <-> z = x \/ In z l.
Proof.
  intros x l; induction l as [|y ys IH]; intro z; simpl.
  - intuition congruence.
  - destruct (order_cmp O x y) eqn:C; simpl.
    + apply (cmp_eq _ O) in C. subst. intuition congruence.
    + intuition congruence.
    + rewrite IH. intuition congruence.
Qed.
Lemma insert_uniq_strong : forall x l, Strong R l -> Strong R (insert_uniq O x l).
Proof.
  intros x l H; induction H as [|y ys Hy Hs IH]; simpl.
  - constructor; constructor.
  - destruct (order_cmp O x y) eqn:C.
    + constructor; assumption.
    + apply (cmp_lt _ O) in C.
      constructor; [|constructor; assumption].
      constructor; [exact C|].
      apply Forall_forall. intros z Hz.
      apply (order_trans _ O x y z C).
      rewrite Forall_forall in Hy. auto.
    + apply (cmp_gt _ O) in C.
      constructor; [|exact IH].
      apply Forall_forall. intros z Hz.
      apply insert_uniq_in in Hz. destruct Hz as [->|Hz]; auto.
      rewrite Forall_forall in Hy. auto.
Qed.
Lemma sort_uniq_in : forall l z, In z (sort_uniq O l) <-> In z l.
Proof.
  induction l as [|x xs IH]; intro z; simpl; [tauto|].
  rewrite insert_uniq_in, IH. intuition congruence.
Qed.
Lemma sort_uniq_strong : forall l, Strong R (sort_uniq O l).
Proof.
  induction l; simpl; [constructor|now apply insert_uniq_strong].
Qed.
Theorem LG_1 : forall l, CanonSet R (sort_uniq O l) (fun x => In x l).
Proof.
  intro l. split.
  - apply strong_adjacent, sort_uniq_strong.
  - apply sort_uniq_in.
Qed.
End AlgorithmicProofs.

(* Exact positional reading of §1.4; no stronger predicate is assumed. *)
Theorem StrictlySorted_index : forall (A : Type) (R : A -> A -> Prop) l,
  StrictlySorted R l <->
  forall i x y, nth_error l i = Some x -> nth_error l (S i) = Some y -> R x y.
Proof.
  intros A R l. induction l as [|a l IH].
  - split.
    + intros _ i x y E F. assert (Hlen : S i < length (@nil A)) by (apply nth_error_Some; congruence). simpl in Hlen. lia.
    + intros _. exact I.
  - destruct l as [|b l].
    + split.
      * intros _ i x y E F. assert (Hlen : S i < length (a::nil)) by (apply nth_error_Some; congruence). simpl in Hlen. lia.
      * intros _. exact I.
    + change ((R a b /\ StrictlySorted R (b::l)) <->
        forall i x y, nth_error (a::b::l) i = Some x ->
          nth_error (a::b::l) (S i) = Some y -> R x y).
      rewrite IH. split.
      * intros [Hhead Htail] i x y E F. destruct i as [|i].
        { simpl in E,F. inversion E; inversion F; subst; exact Hhead. }
        { simpl in E,F. eapply Htail; eauto. }
      * intro H. split.
        { apply (H 0 a b); reflexivity. }
        { intros i x y E F. apply (H (S i) x y); assumption. }
Qed.

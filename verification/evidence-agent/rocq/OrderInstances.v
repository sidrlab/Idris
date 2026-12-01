(* A1-r4 §1.4: actual model orders are constructive. *)
From Stdlib Require Import Arith Lia.
From Idris Require Import Types GenericSpec.
Definition NatOrder : StrictOrder nat.
Proof.
  refine {| order_lt := Nat.lt; order_cmp := Nat.compare |}.
  - exact Nat.lt_irrefl.
  - exact Nat.lt_trans.
  - exact Nat.compare_eq_iff.
  - exact Nat.compare_lt_iff.
  - exact Nat.compare_gt_iff.
Defined.
Definition IdOrder (tag : IdTag) : StrictOrder (Id tag).
Proof.
  refine {| order_lt := fun x y => id_nat x < id_nat y;
            order_cmp := fun x y => Nat.compare (id_nat x) (id_nat y) |}.
  - intros x. lia.
  - intros x y z. lia.
  - intros [x] [y]. simpl. rewrite Nat.compare_eq_iff. split; congruence.
  - intros x y. apply Nat.compare_lt_iff.
  - intros x y. apply Nat.compare_gt_iff.
Defined.
Section Lexicographic.
Context {A B : Type} (OA : StrictOrder A) (OB : StrictOrder B).
Definition lex_lt (x y : A * B) :=
  order_lt OA (fst x) (fst y) \/
  (fst x = fst y /\ order_lt OB (snd x) (snd y)).
Definition lex_cmp (x y : A * B) :=
  match order_cmp OA (fst x) (fst y) with
  | Eq => order_cmp OB (snd x) (snd y)
  | Lt => Lt
  | Gt => Gt
  end.
Lemma lex_irrefl : forall x, ~ lex_lt x x.
Proof.
  intros [a b] H. destruct H as [H|[_ H]]; simpl in H.
  - exact (order_irrefl _ OA a H).
  - exact (order_irrefl _ OB b H).
Qed.
Lemma lex_trans : forall x y z, lex_lt x y -> lex_lt y z -> lex_lt x z.
Proof.
  intros [a b] [c d] [e f]. unfold lex_lt. simpl.
  intros [H|[E H]] [J|[F J]].
  - left. eapply (order_trans _ OA); eauto.
  - left. now subst e.
  - left. now subst c.
  - right. split; [congruence|eapply (order_trans _ OB); eauto].
Qed.
Lemma lex_eq : forall x y, lex_cmp x y = Eq <-> x = y.
Proof.
  intros [a b] [c d]. unfold lex_cmp. simpl.
  destruct (order_cmp OA a c) eqn:E.
  - apply (cmp_eq _ OA) in E. subst c. rewrite (cmp_eq _ OB). split; congruence.
  - split; [discriminate|intro J; inversion J; subst; apply (cmp_lt _ OA) in E;
      exfalso; eapply (order_irrefl _ OA); eassumption].
  - split; [discriminate|intro J; inversion J; subst; apply (cmp_gt _ OA) in E;
      exfalso; eapply (order_irrefl _ OA); eassumption].
Qed.
Lemma lex_cmp_lt : forall x y, lex_cmp x y = Lt <-> lex_lt x y.
Proof.
  intros [a b] [c d]. unfold lex_cmp, lex_lt. simpl.
  destruct (order_cmp OA a c) eqn:E.
  - apply (cmp_eq _ OA) in E. subst c. rewrite (cmp_lt _ OB).
    split; intro H; [right; auto|].
    destruct H as [H|[_ H]]; [exfalso; exact (order_irrefl _ OA a H)|exact H].
  - apply (cmp_lt _ OA) in E. split; [intro; now left|intro; reflexivity].
  - apply (cmp_gt _ OA) in E. split; [discriminate|].
    intros [H|[H _]].
    + exfalso. apply (order_irrefl _ OA a). eapply (order_trans _ OA); eauto.
    + subst c. exfalso. exact (order_irrefl _ OA a E).
Qed.
Lemma lex_cmp_gt : forall x y, lex_cmp x y = Gt <-> lex_lt y x.
Proof.
  intros [a b] [c d]. unfold lex_cmp, lex_lt. simpl.
  destruct (order_cmp OA a c) eqn:E.
  - apply (cmp_eq _ OA) in E. subst c. rewrite (cmp_gt _ OB).
    split; intro H; [right; auto|].
    destruct H as [H|[_ H]]; [exfalso; exact (order_irrefl _ OA a H)|exact H].
  - apply (cmp_lt _ OA) in E. split; [discriminate|].
    intros [H|[H _]].
    + exfalso. apply (order_irrefl _ OA a). eapply (order_trans _ OA); eauto.
    + subst c. exfalso. exact (order_irrefl _ OA a E).
  - apply (cmp_gt _ OA) in E. split; [intro; now left|intro; reflexivity].
Qed.
Definition LexOrder : StrictOrder (A * B) :=
  {| order_lt := lex_lt; order_cmp := lex_cmp;
     order_irrefl := lex_irrefl; order_trans := lex_trans;
     cmp_eq := lex_eq; cmp_lt := lex_cmp_lt; cmp_gt := lex_cmp_gt |}.
End Lexicographic.

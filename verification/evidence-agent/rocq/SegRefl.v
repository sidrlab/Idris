From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import W2Types PageSpec SegSpec SegAlg.
Import ListNotations.

Local Notation endpoint g := (seg_off g + seg_len g).
Local Notation ordered gs :=
  (forall k g h, nth_error gs k = Some g -> nth_error gs (S k) = Some h ->
    seg_off g < seg_off h).

(* The induction invariant shifts the left endpoint after consuming a segment. *)
Local Definition exact_range (gs : list Seg) (start stop : nat) : Prop :=
  (forall g, In g gs -> 1 <= seg_len g /\ start <= seg_off g /\ endpoint g <= stop) /\
  (forall p, start <= p < stop -> exists! k, SegAt gs p k) /\ ordered gs.

Lemma ordered_tail : forall g gs, ordered (g :: gs) -> ordered gs.
Proof. intros g gs H k x y X Y. exact (H (S k) x y X Y). Qed.

Lemma ordered_head : forall g gs h, ordered (g :: gs) -> In h gs -> seg_off g < seg_off h.
Proof.
  intros g gs. revert g. induction gs as [|x xs IH]; intros g h O I; [contradiction|].
  assert (E : seg_off g < seg_off x) by (apply (O 0 g x); reflexivity).
  destruct I as [<-|I]; [exact E|].
  specialize (IH x h (ordered_tail g (x :: xs) O) I). lia.
Qed.

Lemma seg_at_head : forall g gs p, SegAt (g :: gs) p 0 <-> InSpan (seg_off g) (seg_len g) p.
Proof.
  intros. unfold SegAt. simpl. split.
  - intros [x [E H]]. congruence.
  - intros H. exists g. auto.
Qed.
Lemma seg_at_tail : forall g gs p k, SegAt (g :: gs) p (S k) <-> SegAt gs p k.
Proof. reflexivity. Qed.

Lemma chain_sound : forall gs start stop, chainb gs start stop = true ->
  start <= stop /\ exact_range gs start stop.
Proof.
  induction gs as [|g gs IH]; intros start stop E.
  - apply Nat.eqb_eq in E. subst. split; [lia|]. split; [contradiction|].
    split; [intros p H; lia|intros [|k] x y F; discriminate].
  - cbn [chainb] in E. rewrite !andb_true_iff, Nat.eqb_eq, Nat.leb_le in E.
    destruct E as (Sg & L & E). subst start.
    apply IH in E. destruct E as (U & B & C & O).
    split; [lia|]. split.
    + intros h [<-|I]; [lia|]. specialize (B h I). lia.
    + split.
      * intros p I. destruct (lt_dec p (endpoint g)) as [P|P].
        { exists 0. split.
          - apply seg_at_head. unfold InSpan. lia.
          - intros [|k] K; [reflexivity|]. apply seg_at_tail in K.
            destruct K as [h [K H]]. apply nth_error_In in K.
            specialize (B h K). unfold InSpan in H. lia. }
        { destruct (C p) as [k [K U']]; [lia|].
          exists (S k). split; [exact K|].
          intros [|j] J.
          - apply seg_at_head in J. unfold InSpan in J. lia.
          - f_equal. apply U'. exact J. }
      * intros [|k] x y X Y.
        { simpl in X. injection X as <-.
          change (nth_error gs 0 = Some y) in Y.
          apply nth_error_In in Y. specialize (B y Y). lia. }
        { exact (O k x y X Y). }
Qed.

Lemma chain_complete : forall gs start stop, start <= stop ->
  exact_range gs start stop -> chainb gs start stop = true.
Proof.
  induction gs as [|g gs IH]; intros start stop Srange (B & C & O).
  - simpl. apply Nat.eqb_eq.
    destruct (lt_dec start stop) as [I|I]; [|lia].
    destruct (C start) as [k [[h [F _]] _]]; [lia|].
    destruct k; discriminate.
  - pose proof (B g (or_introl eq_refl)) as (L & Lower & Upper).
    assert (Sg : seg_off g = start).
    { destruct (C start) as [k [K _]]; [lia|].
      destruct k as [|k].
      - apply seg_at_head in K. unfold InSpan in K. lia.
      - apply seg_at_tail in K. destruct K as [h [E H]].
        apply nth_error_In in E.
        pose proof (ordered_head g gs h O E). unfold InSpan in H. lia. }
    assert (T : forall h, In h gs -> endpoint g <= seg_off h).
    { intros h I. pose proof (ordered_head g gs h O I) as G.
      pose proof (B h (or_intror I)) as (Hlen & Hl & Hu).
      destruct (lt_dec (seg_off h) (endpoint g)) as [Overlap|Disjoint]; [|lia].
      exfalso.
      destruct (C (seg_off h)) as [k [_ U]]; [lia|].
      apply In_nth_error in I. destruct I as [j E].
      assert (G0 : SegAt (g :: gs) (seg_off h) 0) by
        (apply seg_at_head; unfold InSpan; lia).
      assert (Gj : SegAt (g :: gs) (seg_off h) (S j)).
      { apply seg_at_tail. exists h. split; [exact E|]. unfold InSpan. lia. }
      specialize (U 0 G0) as U0. specialize (U (S j) Gj). congruence. }
    cbn [chainb]. rewrite !andb_true_iff, Nat.eqb_eq, Nat.leb_le.
    repeat split; try assumption. apply IH; [exact Upper|].
    split.
    + intros h I. specialize (T h I). specialize (B h (or_intror I)). lia.
    + split; [|eapply ordered_tail; eauto].
      intros p P. destruct (C p) as [k [K U]]; [lia|]. destruct k as [|k].
      * apply seg_at_head in K. unfold InSpan in K. lia.
      * exists k. split; [exact K|].
        intros j J. specialize (U (S j) J). congruence.
Qed.

Theorem L10_1 : forall gs n, part gs n = true <-> Partition gs n.
Proof.
  intros [|g gs] n; [unfold part, Partition; intuition discriminate|].
  change (chainb (g :: gs) 0 n = true <-> Partition (g :: gs) n).
  unfold Partition. split.
  - intros H. apply chain_sound in H. destruct H as (_ & B & C & O).
    split.
    + intros h I. specialize (B h I). lia.
    + split; [intros p P; apply C; lia|]. split; [exact O|discriminate].
  - intros (B & C & O & _). apply chain_complete; [lia|].
    split; [intros h I; specialize (B h I); lia|].
    split; [intros p P; apply C; lia|exact O].
Qed.

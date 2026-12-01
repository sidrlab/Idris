From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types GenericSpec OrderInstances GenericRefl ManifestAlg
  ManifestRefl PolicyTypes PolicySpec PolicyAlg PolicyRefl PageSpec PageAlg.
Import ListNotations.

Lemma both_none_or_some : forall (A : Type) (xs ys : list A),
  length xs = length ys ->
  (forall k x y, nth_error xs k = Some x -> nth_error ys k = Some y -> x = y) ->
  xs = ys.
Proof.
  intros A xs ys L H. apply nth_error_ext. intro k.
  destruct (nth_error xs k) as [x|] eqn:X, (nth_error ys k) as [y|] eqn:Y; auto.
  - f_equal. eauto.
  - apply nth_error_None in Y.
    assert (k < length xs) by (apply nth_error_Some; congruence). lia.
  - apply nth_error_None in X.
    assert (k < length ys) by (apply nth_error_Some; congruence). lia.
Qed.

Theorem L3_3 : forall m pi t rv f s n ps qs,
  PgCoh m pi t rv f s n ->
  PagesRel m pi t rv f s n ps -> PagesRel m pi t rv f s n qs -> ps = qs.
Proof.
  intros m pi t rv f s n ps qs C (xs & L & X & ->) (ys & L' & Y & ->).
  f_equal. apply both_none_or_some; [congruence|].
  intros k x y E F. apply (C (s+k)); [|eauto|eauto].
  assert (k < length xs) by (apply nth_error_Some; congruence).
  unfold InSpan. lia.
Qed.

Lemma liveb_ref : forall m pi t rv f a,
  In a (anchors m) /\ liveb pi t rv f a = true <-> Live m pi t rv f a.
Proof.
  intros. unfold liveb, Live, verifiedb.
  rewrite !andb_true_iff, !id_eqb_spec.
  rewrite <- revAb_ref. destruct (revAb pi (aid a) t), (ast a); simpl;
    intuition discriminate.
Qed.

Lemma intersecting_ref : forall m pi t rv f s n a,
  In a (intersecting m pi t rv f s n) <->
  Live m pi t rv f a /\ exists p, InSpan (aoff a) (alen a) p /\ InSpan s n p.
Proof.
  intros. unfold intersecting. rewrite filter_In, andb_true_iff.
  unfold overlapsb, InSpan. rewrite Nat.ltb_lt, Nat.min_glb_lt_iff.
  split.
  - intros (I & L & A & B). split; [apply liveb_ref; auto|].
    exists (Nat.max (aoff a) s).
    pose proof (Nat.le_max_l (aoff a) s).
    pose proof (Nat.le_max_r (aoff a) s). lia.
  - intros [L [p [[A B] [C D]]]].
    apply liveb_ref in L. destruct L as [I L].
    pose proof (Nat.max_lub _ _ _ A C). intuition lia.
Qed.

Lemma used_ref : forall m pi t rv f s n,
  CanonSet (order_lt (IdOrder AnchorTag)) (used m pi t rv f s n) (UsedSet m pi t rv f s n).
Proof.
  intros. unfold used.
  destruct (LG_1 (IdOrder AnchorTag) (map aid (intersecting m pi t rv f s n))) as [S M].
  split; [exact S|]. intro x.
  rewrite M, in_map_iff. unfold UsedSet. split.
  - intros [a [E I]]. apply intersecting_ref in I. exists a. tauto.
  - intros (a & L & E & I). exists a. split; [exact E|].
    apply intersecting_ref. auto.
Qed.

Lemma pages_at_ref : forall m pi t rv f s n p g, InSpan s n p ->
  In g (pages_at (intersecting m pi t rv f s n) p) <-> PageAt m pi t rv f p g.
Proof.
  intros m pi t rv f s n p g Hp. unfold pages_at, PageAt, spanb, InSpan in *.
  rewrite in_map_iff. split.
  - intros [a [E Ha]]. apply filter_In in Ha. destruct Ha as [I P].
    apply intersecting_ref in I. apply andb_true_iff in P.
    rewrite Nat.leb_le, Nat.ltb_lt in P. exists a. tauto.
  - intros (a & L & H & E). exists a. split; [exact E|].
    apply filter_In. split.
    + apply intersecting_ref. eauto.
    + rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. exact H.
Qed.

Lemma choose_page_list : forall aa p g, choose_page aa p = Some g <->
  In g (pages_at aa p) /\ forall h, In h (pages_at aa p) -> g = h.
Proof.
  intros. unfold choose_page. destruct (pages_at aa p) as [|x xs]; simpl.
  - intuition discriminate.
  - destruct (forallb (id_eqb x) xs) eqn:E.
    + (* Agreement is reflected through membership in the tail. *)
      assert (H : forall h, In h xs -> x = h).
      { intros h I. apply id_eqb_spec. exact (proj1 (forallb_forall _ _) E h I). }
      split.
      * intros J. injection J as ->. split; auto. intros h [<-|I]; auto.
      * intros [_ U]. f_equal. symmetry. apply U. auto.
    + split; [discriminate|]. intros [I U].
      assert (F : forallb (id_eqb x) xs = true).
      { apply forallb_forall. intros h H. apply id_eqb_spec.
        transitivity g; [symmetry; apply U; auto|apply U; auto]. }
      congruence.
Qed.

Lemma choose_page_ref : forall m pi t rv f s n p g, InSpan s n p ->
  choose_page (intersecting m pi t rv f s n) p = Some g <->
    PageAt m pi t rv f p g /\ forall h, PageAt m pi t rv f p h -> g = h.
Proof.
  intros. rewrite choose_page_list, (pages_at_ref m pi t rv f s n p g H).
  split; intros [I U]; split; [exact I| |exact I|];
    intros h P; apply U; now apply (pages_at_ref m pi t rv f s n p h).
Qed.

Lemma choose_pages_sound : forall aa s n gs, choose_pages aa s n = Some gs ->
  length gs = n /\ forall k g, nth_error gs k = Some g -> choose_page aa (s+k) = Some g.
Proof.
  intros aa s n. revert s. induction n as [|n IH]; intros s gs E.
  - simpl in E. inversion E; subst. split; [reflexivity|].
    intros k. destruct k; discriminate.
  - cbn [choose_pages] in E.
    destruct (choose_page aa s) as [x|] eqn:X; [|discriminate].
    destruct (choose_pages aa (S s) n) as [xs|] eqn:Y; [|discriminate].
    injection E as <-. apply IH in Y. destruct Y as [L H].
    split; [simpl; lia|]. intros [|k] g E.
    + replace (s + 0) with s by lia. simpl in E. congruence.
    + replace (s + S k) with (S s+k) by lia. apply H. exact E.
Qed.

Lemma choose_pages_complete : forall aa s n,
  (forall p, InSpan s n p -> exists g, choose_page aa p = Some g) ->
  exists gs, choose_pages aa s n = Some gs.
Proof.
  intros aa s n. revert s. induction n as [|n IH]; intros s H.
  - exists []. reflexivity.
  - assert (G : exists g, choose_page aa s = Some g) by (apply H; unfold InSpan; lia).
    destruct G as [g G].
    assert (T : exists gs, choose_pages aa (S s) n = Some gs).
    { apply IH. intros p P. apply H. unfold InSpan in *. lia. }
    destruct T as [gs T]. exists (g :: gs). simpl. now rewrite G, T.
Qed.

Section Reflection.
Context (m : Manifest) (pi : Policy) (t : Time) (rv : RevId) (f : FacId) (s n : nat).
Local Notation aa := (intersecting m pi t rv f s n).
Local Notation C := (Covered m pi t rv f s n).
Local Notation P := (PgCoh m pi t rv f s n).

Lemma selected_pages_sound : forall gs, choose_pages aa s n = Some gs ->
  C /\ P /\ PagesRel m pi t rv f s n (compress_pages gs).
Proof.
  intros gs E. apply choose_pages_sound in E. destruct E as [L H].
  assert (U : forall p, InSpan s n p -> exists g,
    PageAt m pi t rv f p g /\ forall h, PageAt m pi t rv f p h -> g = h).
  { intros p Hp.
    assert (K : p - s < length gs) by (unfold InSpan in Hp; lia).
    apply nth_error_Some in K. destruct (nth_error gs (p-s)) as [g|] eqn:F; [|contradiction].
    specialize (H _ _ F). replace (s + (p-s)) with p in H by (unfold InSpan in Hp; lia).
    exists g. now apply choose_page_ref in H. }
  split.
  - intros p Hp. destruct (U p Hp) as [g [I _]]. eauto.
  - split.
    + intros p g h Hp G H'. destruct (U p Hp) as [x [_ J]].
      transitivity x; [symmetry|]; auto.
    + exists gs. repeat split; auto.
      intros k g K.
      assert (B : k < length gs) by (apply nth_error_Some; congruence).
      assert (I : InSpan s n (s+k)) by (unfold InSpan; lia).
      specialize (H _ _ K). apply choose_page_ref in H; tauto.
Qed.

Lemma selected_pages_complete : C -> P -> exists gs, choose_pages aa s n = Some gs.
Proof.
  intros HC HP. apply choose_pages_complete. intros p I.
  destruct (HC p I) as [g G]. exists g. apply choose_page_ref; auto.
  split; [exact G|]. intros h H. eapply HP; eauto.
Qed.

Theorem L10_2_some : forall ps ids, cover m pi t rv f s n = Some (ps, ids) <->
  C /\ P /\ PagesRel m pi t rv f s n ps /\
  CanonSet (order_lt (IdOrder AnchorTag)) ids (UsedSet m pi t rv f s n).
Proof.
  intros ps ids. unfold cover.
  destruct (choose_pages aa s n) as [gs|] eqn:E.
  - pose proof (selected_pages_sound gs E) as (HC & HP & R).
    pose proof (used_ref m pi t rv f s n) as S.
    split.
    + intros F. injection F as <- <-. auto.
    + intros (_ & _ & R' & S').
      f_equal. f_equal.
      * exact (L3_3 m pi t rv f s n _ _ HP R R').
      * exact (LG_2 _ (order_irrefl _ (IdOrder AnchorTag))
          (order_trans _ (IdOrder AnchorTag)) _ _ _ S S').
  - split; [discriminate|]. intros (HC & HP & _).
    destruct (selected_pages_complete HC HP) as [gs J]. congruence.
Qed.

Theorem L10_2_none : cover m pi t rv f s n = None <-> ~ (C /\ P).
Proof.
  unfold cover. destruct (choose_pages aa s n) as [gs|] eqn:E.
  - pose proof (selected_pages_sound gs E) as (HC & HP & _).
    split; [discriminate|tauto].
  - split; [|reflexivity]. intros _ [HC HP].
    destruct (selected_pages_complete HC HP) as [gs J]. congruence.
Qed.
End Reflection.

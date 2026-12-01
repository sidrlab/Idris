From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec TextAlg TextRefl ManifestSpec ManifestAlg.
Lemma nodup_map_unique : forall (A B : Type) (f : A -> B) l x y,
  NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l; induction l as [|a l IH]; intros x y H Hx Hy Heq.
  - contradiction.
  - simpl in Hx, Hy, H. inversion H as [|? ? Hnot Hnd]; subst.
    destruct Hx as [<-|Hx], Hy as [<-|Hy].
    + reflexivity.
    + exfalso. apply Hnot. rewrite Heq. now apply in_map.
    + exfalso. apply Hnot. rewrite <- Heq. now apply in_map.
    + eapply IH; eauto.
Qed.
Theorem L3_1 : forall s g m e f, WF_K s g m ->
  In e (entries m) -> In f (entries m) -> eid e = eid f -> e = f.
Proof.
  intros s g m e f H. destruct H as [[H _] _].
  now apply (nodup_map_unique Entry EvId eid (entries m) e f H).
Qed.
Lemma win_length : forall e, length (win e) =
  length (cl e) + length (txt e) + length (cr e).
Proof. intro e. unfold win. rewrite !app_length. lia. Qed.
Lemma win_cl : forall e i, i < length (cl e) ->
  nth_error (win e) i = nth_error (cl e) i.
Proof. intros. unfold win. now rewrite nth_error_app1. Qed.
Lemma win_txt : forall e i, i < length (txt e) ->
  nth_error (win e) (length (cl e) + i) = nth_error (txt e) i.
Proof.
  intros e i H. unfold win. rewrite nth_error_app2 by lia.
  replace (length (cl e) + i - length (cl e)) with i by lia.
  now rewrite nth_error_app1.
Qed.
Lemma win_cr : forall e i, i < length (cr e) ->
  nth_error (win e) (length (cl e) + length (txt e) + i) = nth_error (cr e) i.
Proof.
  intros e i H. unfold win. rewrite nth_error_app2 by lia.
  rewrite nth_error_app2 by lia.
  f_equal. lia.
Qed.
Lemma at_txt : forall e i, length (cl e) <= base e -> i < length (txt e) ->
  at_pos e (base e + i) = nth_error (txt e) i.
Proof.
  intros e i Hcl Hi. unfold at_pos, lo, hi.
  assert (H1 : (base e - length (cl e) <=? base e + i) = true)
    by (apply Nat.leb_le; lia).
  assert (H2 : (base e + i <? base e + length (txt e) + length (cr e)) = true)
    by (apply Nat.ltb_lt; lia).
  rewrite H1, H2. simpl.
  replace (base e + i - (base e - length (cl e))) with (length (cl e) + i) by lia.
  now apply win_txt.
Qed.
Theorem L3_4 : forall e, length (cl e) <= base e ->
  (length (win e) = length (cl e) + length (txt e) + length (cr e) /\
   hi e - lo e = length (win e)) /\
  ((forall i, i < length (cl e) -> nth_error (win e) i = nth_error (cl e) i) /\
   (forall i, i < length (txt e) -> nth_error (win e) (length (cl e) + i) = nth_error (txt e) i) /\
   (forall i, i < length (cr e) -> nth_error (win e) (length (cl e) + length (txt e) + i) = nth_error (cr e) i)) /\
  (forall i, i < length (txt e) -> at_pos e (base e + i) = nth_error (txt e) i) /\
  (sot e <-> lo e = 0).
Proof.
  intros e H. repeat split.
  - apply win_length.
  - unfold hi, lo. rewrite win_length. lia.
  - apply win_cl.
  - apply win_txt.
  - apply win_cr.
  - intros i Hi. exact (at_txt e i H Hi).
  - unfold sot, lo in *. lia.
  - unfold sot, lo in *. lia.
Qed.

Definition interval_subset (s n b l : nat) : Prop :=
  forall p, s <= p < s+n -> b <= p < b+l.
(* Includes the vacuous empty interval (n=0); no extra bound is assumed. *)
Theorem L3_2 : forall s g m e f start n,
  WF_K s g m -> In e (entries m) -> In f (entries m) -> erev e = erev f ->
  interval_subset start n (base e) (length (txt e)) ->
  interval_subset start n (base f) (length (txt f)) ->
  slice (txt e) (start-base e) n = slice (txt f) (start-base f) n.
Proof.
  intros s g m e f start n Hwf He Hf Hrev Hsube Hsubf.
  destruct n as [|n].
  { reflexivity. }
  assert (Hse : base e <= start).
  { specialize (Hsube start). lia. }
  assert (Hsf : base f <= start).
  { specialize (Hsubf start). lia. }
  assert (Hle : start-base e + S n <= length (txt e)).
  { specialize (Hsube (start+n)). lia. }
  assert (Hlf : start-base f + S n <= length (txt f)).
  { specialize (Hsubf (start+n)). lia. }
  pose proof Hwf as H3.
  destruct H3 as [_ [_ [H3 [H4 _]]]].
  destruct (H3 e He) as [Hcle _].
  destruct (H3 f Hf) as [Hclf _].
  destruct (H4 e f He Hf Hrev) as [_ [_ Hcoh]].
  destruct (L2_2 (txt e) (start-base e) (S n) Hle) as [Hlene _].
  destruct (L2_2 (txt f) (start-base f) (S n) Hlf) as [Hlenf _].
  apply list_index_ext; [rewrite Hlene, Hlenf; reflexivity|].
  intros i Hi. rewrite Hlene in Hi.
  rewrite !slice_index by assumption.
  set (ie := start-base e+i).
  set (jf := start-base f+i).
  assert (Hei : ie < length (txt e)) by (unfold ie; lia).
  assert (Hfj : jf < length (txt f)) by (unfold jf; lia).
  assert (Ep : base e + ie = start+i) by (unfold ie; lia).
  assert (Fp : base f + jf = start+i) by (unfold jf; lia).
  pose proof (at_txt e ie Hcle Hei) as E.
  pose proof (at_txt f jf Hclf Hfj) as F.
  rewrite Ep in E. rewrite Fp in F.
  destruct (nth_error (txt e) ie) as [x|] eqn:Ex.
  2: { apply nth_error_None in Ex. lia. }
  destruct (nth_error (txt f) jf) as [y|] eqn:Ey.
  2: { apply nth_error_None in Ey. lia. }
  f_equal. eapply Hcoh; eauto.
Qed.

Print Assumptions L3_1.
Print Assumptions L3_2.
Print Assumptions L3_4.

(* Reflection infrastructure: generic quantifier and guarded checks. *)
Lemma id_eqb_spec : forall tag (x y : Id tag), id_eqb x y = true <-> x = y.
Proof.
  intros tag [x] [y]. unfold id_eqb. simpl. rewrite Nat.eqb_eq.
  split; intro H; congruence.
Qed.
Lemma opt_b_spec : forall (A : Type) (b : A -> bool) (P : A -> Prop) o,
  (forall x, b x = true <-> P x) ->
  opt_b b o = true <-> forall x, o = Some x -> P x.
Proof.
  intros A b P [v|] H; simpl.
  - rewrite H. split; intros E.
    + intros x J. inversion J; subst; exact E.
    + apply E with (x:=v). reflexivity.
  - split; intros E; [intros x J; discriminate|reflexivity].
Qed.
Lemma allb_ref : forall (A : Type) (b : A -> bool) (P : A -> Prop) l,
  (forall x, b x = true <-> P x) ->
  forallb b l = true <-> forall x, In x l -> P x.
Proof.
  intros A b P l H. rewrite forallb_forall.
  split; intros E x Hx.
  - apply (proj1 (H x)). exact (E x Hx).
  - apply (proj2 (H x)). exact (E x Hx).
Qed.
Lemma pairb_ref : forall (A : Type) (b : A -> A -> bool) (P : A -> A -> Prop) l,
  (forall x y, b x y = true <-> P x y) ->
  pairb b l = true <-> forall x y, In x l -> In y l -> P x y.
Proof.
  intros A b P l H. unfold pairb. rewrite forallb_forall.
  split.
  - intros E x y Hx Hy. specialize (E x Hx). rewrite forallb_forall in E.
    apply (proj1 (H x y)). exact (E y Hy).
  - intros E x Hx. apply forallb_forall. intros y Hy. apply (proj2 (H x y)). exact (E x y Hx Hy).
Qed.
Lemma guard_ref : forall (b c : bool) (P Q : Prop), (b = true <-> P) -> (c = true <-> Q) ->
  (if b then c else true) = true <-> (P -> Q).
Proof. intros [] [] P Q Hb Hc; simpl in *; intuition congruence. Qed.
Lemma exists_eq_ref : forall (A : Type) (eqb : A -> A -> bool) x l,
  (forall a b, eqb a b = true <-> a = b) ->
  existsb (eqb x) l = true <-> In x l.
Proof.
  intros A eqb x l H. rewrite existsb_exists.
  split.
  - intros [y [Hy E]]. apply H in E. now subst.
  - intro E. exists x. split; [assumption|apply H; reflexivity].
Qed.
Lemma nodupb_ref : forall (A : Type) (eqb : A -> A -> bool) l,
  (forall a b, eqb a b = true <-> a = b) ->
  nodupb eqb l = true <-> NoDup l.
Proof.
  intros A eqb l H. induction l as [|x xs IH]; simpl.
  - split; intro; [constructor|reflexivity].
  - rewrite andb_true_iff, negb_true_iff, IH.
    pose proof (exists_eq_ref A eqb x xs H) as E.
    assert (F : existsb (eqb x) xs = false <-> ~ In x xs).
    { destruct (existsb (eqb x) xs); simpl in *; intuition congruence. }
    rewrite F. split.
    + intros [Hn Hd]. constructor; assumption.
    + intro Hnd. inversion Hnd; auto.
Qed.
Lemma num_b_ref : forall n, num_b n = true <-> bounded n.
Proof. intro n. apply bounded_widthb_spec. Qed.
Lemma dig_b_ref : forall s n, dig_b s n = true <-> bounded_digest s n.
Proof. intros. apply bounded_widthb_spec. Qed.
(* Do not unfold the mathematical bounds during propositional proofs:
   2^64 is a specification value, not a unary computation. *)
Local Opaque bounded_width bounded bounded_digest.
Lemma num_list_ref : forall xs, forallb num_b xs = true <-> Forall bounded xs.
Proof.
  intro xs. rewrite Forall_forall. apply allb_ref. exact num_b_ref.
Qed.
Lemma text_b_ref : forall x, text_b x = true <-> bounded_text x.
Proof.
  intro x. unfold text_b, bounded_text.
  rewrite !andb_true_iff, !num_b_ref, num_list_ref. tauto.
Qed.
Lemma entry_b_ref : forall s e, entry_b s e = true <-> bounded_entry s e.
Proof.
  intros s e. unfold entry_b, bounded_entry.
  rewrite !andb_true_iff, !dig_b_ref, !num_b_ref, !text_b_ref, num_list_ref.
  destruct (rlen e); cbn [opt_b option_bounded]; rewrite ?num_b_ref; tauto.
Qed.
Lemma anchor_b_ref : forall s a, anchor_b s a = true <-> bounded_anchor s a.
Proof.
  intros s a. unfold anchor_b, bounded_anchor.
  rewrite !andb_true_iff, !dig_b_ref, !num_b_ref, !text_b_ref.
  destruct (reviewer (basis a)); cbn [opt_b]; rewrite ?num_b_ref; tauto.
Qed.
Lemma k1b_ref : forall m, k1b m = true <-> K1 m.
Proof.
  intro m. unfold k1b, K1. rewrite andb_true_iff.
  rewrite (nodupb_ref EvId (@id_eqb EvTag) (map eid (entries m)) (id_eqb_spec EvTag)).
  rewrite (nodupb_ref AnchorId (@id_eqb AnchorTag) (map aid (anchors m)) (id_eqb_spec AnchorTag)).
  tauto.
Qed.
Lemma k2b_ref : forall m, k2b m = true <-> K2 m.
Proof.
  intro m. unfold k2b, K2. apply allb_ref.
  intro e. rewrite !andb_true_iff, !validb_spec. tauto.
Qed.
Lemma k3b_ref : forall m, k3b m = true <-> K3 m.
Proof.
  intro m. unfold k3b, K3. apply allb_ref.
  intro e. rewrite !andb_true_iff, Nat.leb_le, num_b_ref.
  rewrite (opt_b_spec nat (fun L => hi e <=? L) (fun L => hi e <= L)).
  - tauto.
  - apply Nat.leb_le.
Qed.
Lemma at_some_inside : forall e p x, at_pos e p = Some x -> lo e <= p < hi e.
Proof.
  intros e p x. unfold at_pos.
  destruct ((lo e <=? p) && (p <? hi e)) eqn:E; [|discriminate].
  intros _. apply andb_true_iff in E. destruct E as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. lia.
Qed.
Lemma agree_at_ref : forall e f p, agree_at e f p = true <->
  forall x y, at_pos e p = Some x -> at_pos f p = Some y -> x = y.
Proof.
  intros e f p. unfold agree_at.
  destruct (at_pos e p) as [a|], (at_pos f p) as [b|].
  - rewrite Nat.eqb_eq. split.
    + intros H x y E F. congruence.
    + intro H. exact (H a b eq_refl eq_refl).
  - split; [intros H x y E F; discriminate F|intros; reflexivity].
  - split; [intros H x y E F; discriminate E|intros; reflexivity].
  - split; [intros H x y E F; discriminate E|intros; reflexivity].
Qed.
Lemma k4range_ref : forall e f,
  forallb (agree_at e f) (seq (lo e) (hi e-lo e)) = true <->
  forall p x y, at_pos e p = Some x -> at_pos f p = Some y -> x = y.
Proof.
  intros e f. rewrite forallb_forall.
  split.
  - intros H p x y E F. pose proof (at_some_inside e p x E) as Hp.
    assert (Hseq : In p (seq (lo e) (hi e-lo e))) by (apply in_seq; lia).
    exact (proj1 (agree_at_ref e f p) (H p Hseq) x y E F).
  - intros H p Hp. apply agree_at_ref. eauto.
Qed.
Lemma k4pair_ref : forall e f, k4pair e f = true <->
  (erev e = erev f -> eobj e = eobj f /\
   (forall L, rlen e = Some L -> hi f <= L /\
    (forall L', rlen f = Some L' -> L = L')) /\
   (forall p x y, at_pos e p = Some x -> at_pos f p = Some y -> x = y)).
Proof.
  intros e f. unfold k4pair. apply guard_ref; [apply id_eqb_spec|].
  rewrite !andb_true_iff, id_eqb_spec, k4range_ref.
  rewrite (opt_b_spec nat (fun L => (hi f <=? L) && opt_b (Nat.eqb L) (rlen f)) (fun L => hi f <= L /\
    forall L', rlen f = Some L' -> L = L')).
  - tauto.
  - intro L. rewrite andb_true_iff, Nat.leb_le.
    rewrite (opt_b_spec nat (Nat.eqb L) (fun L' => L = L')); [tauto|apply Nat.eqb_eq].
Qed.
Lemma k4b_ref : forall m, k4b m = true <-> K4 m.
Proof.
  intro m. unfold k4b, K4. apply pairb_ref. apply k4pair_ref.
Qed.
Lemma k5b_ref : forall m, k5b m = true <-> K5 m.
Proof.
  intro m. unfold k5b, K5. apply allb_ref. intro a.
  rewrite !andb_true_iff, Nat.leb_le, num_b_ref, existsb_exists, forallb_forall.
  split.
  - intros [H1 [H2 [Hex Hall]]]. split; [exact H1|]. split; [exact H2|]. split.
    + destruct Hex as [e [He E]]. exists e. split; [exact He|now apply id_eqb_spec].
    + intros e L He Hr Hl. specialize (Hall e He).
      assert (J : id_eqb (erev e) (arev a) = true) by (now apply id_eqb_spec).
      rewrite J, Hl in Hall. simpl in Hall. now apply Nat.leb_le.
  - intros [H1 [H2 [Hex Hall]]]. split; [exact H1|]. split; [exact H2|]. split.
    + destruct Hex as [e [He E]]. exists e. split; [exact He|now apply id_eqb_spec].
    + intros e He. destruct (id_eqb (erev e) (arev a)) eqn:J; [|reflexivity].
      apply id_eqb_spec in J. destruct (rlen e) eqn:Hl; simpl; [|reflexivity].
      apply Nat.leb_le. eapply Hall; eauto.
Qed.
Lemma closed_ref : forall e p, inside_closed e p = true <-> lo e <= p <= hi e.
Proof. intros. unfold inside_closed. rewrite andb_true_iff, !Nat.leb_le. tauto. Qed.
Lemma not_false_ref : forall o, not_false o = true <-> o <> Some false.
Proof. intros [[|]|]; simpl; intuition congruence. Qed.
Lemma agree_answer_ref : forall g e f p, agree_answer g e f p = true <->
  forall v w, ask g e p = Some v -> ask g f p = Some w -> v = w.
Proof.
  intros g e f p. unfold agree_answer.
  destruct (ask g e p) as [a|], (ask g f p) as [b|].
  - rewrite Bool.eqb_true_iff. split.
    + intros H v w E F. congruence.
    + intro H. exact (H a b eq_refl eq_refl).
  - split; [intros H v w E F; discriminate F|intros; reflexivity].
  - split; [intros H v w E F; discriminate E|intros; reflexivity].
  - split; [intros H v w E F; discriminate E|intros; reflexivity].
Qed.
Lemma window_order : forall e, lo e <= hi e.
Proof. intro e. unfold lo, hi. lia. Qed.
Lemma k7a_ref : forall m, k7a m = true <->
  forall e p, In e (entries m) -> In p (att e) -> base e <= p <= base e + length (txt e).
Proof.
  intro m. unfold k7a. rewrite forallb_forall.
  split.
  - intros H e p He Hp. specialize (H e He). rewrite forallb_forall in H.
    specialize (H p Hp). apply andb_true_iff in H. destruct H as [Ha Hb].
    apply Nat.leb_le in Ha, Hb. lia.
  - intros H e He. apply forallb_forall. intros p Hp.
    specialize (H e p He Hp). apply andb_true_iff. split; apply Nat.leb_le; lia.
Qed.
Lemma k7bp_ref : forall g e f, k7bpair g e f = true <->
  (erev e = erev f -> forall p, In p (att e) -> lo f <= p <= hi f ->
    ask g f p <> Some false).
Proof.
  intros g e f. unfold k7bpair. apply guard_ref; [apply id_eqb_spec|].
  apply allb_ref. intro p. apply guard_ref; [apply closed_ref|apply not_false_ref].
Qed.
Lemma k7cp_ref : forall g e f, k7cpair g e f = true <->
  (erev e = erev f -> forall p v w, lo e <= p <= hi e -> lo f <= p <= hi f ->
    ask g e p = Some v -> ask g f p = Some w -> v = w).
Proof.
  intros g e f. unfold k7cpair. apply guard_ref; [apply id_eqb_spec|].
  rewrite forallb_forall. pose proof (window_order e) as Hord.
  split.
  - intros H p v w He Hf E F.
    assert (Hp : In p (seq (lo e) (S (hi e-lo e)))) by (apply in_seq; lia).
    specialize (H p Hp). assert (J : inside_closed f p = true) by (apply closed_ref; exact Hf).
    rewrite J in H. exact (proj1 (agree_answer_ref g e f p) H v w E F).
  - intros H p Hp. apply in_seq in Hp.
    destruct (inside_closed f p) eqn:J; [|reflexivity].
    apply closed_ref in J. apply agree_answer_ref. intros v w E F.
    apply (H p v w); [lia|exact J|exact E|exact F].
Qed.
Lemma k7b_ref : forall g m, k7b g m = true <-> K7 g m.
Proof.
  intros g m. unfold k7b, K7. rewrite !andb_true_iff, k7a_ref.
  rewrite (pairb_ref Entry (k7bpair g)
    (fun e f => erev e = erev f -> forall p, In p (att e) -> lo f <= p <= hi f ->
      ask g f p <> Some false) (entries m)) by apply k7bp_ref.
  rewrite (pairb_ref Entry (k7cpair g)
    (fun e f => erev e = erev f -> forall p v w, lo e <= p <= hi e -> lo f <= p <= hi f ->
      ask g e p = Some v -> ask g f p = Some w -> v = w) (entries m)) by apply k7cp_ref.
  split.
  - intros [Ha [Hb Hc]]. split; [exact Ha|]. split.
    + intros e f p He Hf Hr Hp Hwin.
      exact (Hb e f He Hf Hr p Hp Hwin).
    + intros e f p v w He Hf Hr Hw1 Hw2 E F.
      exact (Hc e f He Hf Hr p v w Hw1 Hw2 E F).
  - intros [Ha [Hb Hc]]. split; [exact Ha|]. split.
    + intros e f He Hf Hr p Hp Hwin.
      exact (Hb e f p He Hf Hr Hp Hwin).
    + intros e f He Hf Hr p v w Hw1 Hw2 E F.
      exact (Hc e f p v w He Hf Hr Hw1 Hw2 E F).
Qed.
Lemma k8b_ref : forall s m, k8b s m = true <-> K8 s m.
Proof.
  intros s m. unfold k8b, K8. rewrite !andb_true_iff, !num_b_ref,
    !forallb_forall, !Forall_forall.
  split.
  - intros [H1 [H2 [H3 [He Ha]]]].
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split.
    + intros e E. exact (proj1 (entry_b_ref s e) (He e E)).
    + intros a E. exact (proj1 (anchor_b_ref s a) (Ha a E)).
  - intros [H1 [H2 [H3 [He Ha]]]].
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split.
    + intros e E. exact (proj2 (entry_b_ref s e) (He e E)).
    + intros a E. exact (proj2 (anchor_b_ref s a) (Ha a E)).
Qed.
Theorem L3_5 : forall s g m, wf_K s g m = true <-> WF_K s g m.
Proof.
  intros s g m. unfold wf_K, WF_K, k6b, K6.
  rewrite !andb_true_iff, k1b_ref, k2b_ref, k3b_ref, k4b_ref, k5b_ref, k7b_ref, k8b_ref.
  tauto.
Qed.

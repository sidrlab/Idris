From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec W2Types ManifestAlg ManifestRefl InputSpec InputAlg.
Import ListNotations.

Theorem L6_1 : forall sigma c, wf_c sigma c = true <-> WF_c sigma c.
Proof.
  intros sigma c. unfold wf_c, WF_c.
  rewrite !andb_true_iff, !num_b_ref.
  destruct (c_sel c); simpl; [rewrite dig_b_ref|]; tauto.
Qed.

Lemma bounded_item_ref : forall sigma s, bounded_itemb sigma s = true <-> bounded_item sigma s.
Proof.
  intros sigma [p ev off len [preq|]|p qr|p tag b];
    unfold bounded_itemb, bounded_item; cbn [opt_b pid];
    repeat rewrite andb_true_iff; repeat rewrite num_b_ref; repeat rewrite dig_b_ref; tauto.
Qed.

Lemma firstn_member : forall (A : Type) (xs : list A) i x,
  In x (firstn i xs) <-> exists j, j < i /\ nth_error xs j = Some x.
Proof.
  intros A xs i x.
  split.
  - intros I. apply In_nth_error in I. destruct I as [j E].
    rewrite nth_error_firstn in E.
    destruct (j <? i) eqn:H; [|discriminate].
    exists j. now rewrite <- Nat.ltb_lt.
  - intros [j [H E]]. apply nth_error_In with (n := j).
    rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) H).
    exact E.
Qed.

Lemma is_q_ref : forall qr s, is_q qr s = true <-> exists ev off len preq, s = SQ qr ev off len preq.
Proof.
  intros qr [p ev off len preq|p q|p tag b]; cbn [is_q].
  - rewrite id_eqb_spec. split.
    + intros ->. eauto.
    + intros [? [? [? [? E]]]]. now injection E.
  - split; [discriminate|intros [? [? [? [? E]]]]; discriminate].
  - split; [discriminate|intros [? [? [? [? E]]]]; discriminate].
Qed.

Lemma prefix_basis : forall xs i qr, existsb (is_q qr) (firstn i xs) = true <->
  exists j ev off len preq, j < i /\ nth_error xs j = Some (SQ qr ev off len preq).
Proof.
  intros xs i qr. rewrite existsb_exists. split.
  - intros [s [Hs Hb]]. apply is_q_ref in Hb. destruct Hb as [ev [off [len [preq ->]]]].
    apply firstn_member in Hs. destruct Hs as [j Hj].
    exists j, ev, off, len, preq. exact Hj.
  - intros [j [ev [off [len [preq [Hj E]]]]]].
    exists (SQ qr ev off len preq). split.
    + apply firstn_member. eauto.
    + apply is_q_ref. eauto.
Qed.

Lemma earlier_q_ref : forall xs, forallb (earlier_qb xs) (seq 0 (length xs)) = true <-> EarlierQ xs.
Proof.
  intros xs. unfold EarlierQ. rewrite forallb_forall. split.
  - intros H i p qr E. specialize (H i).
    assert (Hi : i < length xs) by (apply nth_error_Some; congruence).
    assert (Hin : In i (seq 0 (length xs))) by (apply in_seq; lia).
    specialize (H Hin). unfold earlier_qb in H. rewrite E in H. now apply prefix_basis in H.
  - intros H i _. unfold earlier_qb. destruct (nth_error xs i) as [[|p qr|]|] eqn:E;
      try reflexivity.
    apply prefix_basis. exact (H i p qr E).
Qed.

Theorem L7_1 : forall sigma nmax sk, wf_unit sigma nmax sk = true <-> WF_unit sigma nmax sk.
Proof.
  intros sigma nmax sk. unfold wf_unit, WF_unit.
  rewrite !andb_true_iff, Nat.leb_le, !num_b_ref, earlier_q_ref.
  rewrite nodupb_ref by apply id_eqb_spec.
  rewrite (allb_ref _ _ (bounded_item sigma)) by apply bounded_item_ref.
  rewrite Forall_forall.
  tauto.
Qed.

Lemma select_key_in : forall {A tag} (key : A -> Id tag) x xs a,
  In a (select_key key x xs) <-> In a xs /\ key a = x.
Proof.
  intros. unfold select_key. rewrite filter_In, id_eqb_spec. reflexivity.
Qed.

Lemma select_key_count : forall {A tag} (key : A -> Id tag) x xs,
  length (select_key key x xs) = key_count key x xs.
Proof.
  intros A tag key x xs. induction xs as [|a xs IH]; [reflexivity|].
  unfold select_key, key_count in *. simpl. fold (filter (fun a => id_eqb (key a) x) xs).
  destruct (id_eq_dec (key a) x) as [E|E].
  - apply id_eqb_spec in E. rewrite E. simpl. now rewrite IH.
  - destruct (id_eqb (key a) x) eqn:H; [apply id_eqb_spec in H; contradiction|exact IH].
Qed.

Lemma select_key_single : forall {A tag} (key : A -> Id tag) x xs a,
  select_key key x xs = [a] <-> key_count key x xs = 1 /\ In a xs /\ key a = x.
Proof.
  intros. rewrite <- select_key_count, <- select_key_in.
  destruct (select_key key x xs) as [|b [|c xs']]; cbn.
  - intuition discriminate.
  - split.
    + intros E. inversion E; auto.
    + intros [_ [E|[]]]. now subst.
  - intuition discriminate.
Qed.

Theorem L10_4_payload : forall p xs row,
  payload_rows p xs = [row] <-> key_count fst p xs = 1 /\ In row xs /\ fst row = p.
Proof. intros. apply select_key_single. Qed.

Theorem L10_4_record : forall proc xs r,
  record_rows proc xs = [r] <-> key_count rec_id proc xs = 1 /\ In r xs /\ rec_id r = proc.
Proof. intros. apply select_key_single. Qed.

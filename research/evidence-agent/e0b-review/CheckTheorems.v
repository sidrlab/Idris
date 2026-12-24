(* The theorems of ../E0B.md about gate_b in the wording of the specification: T1′_b, T5_b, T7-view_b,
   the reasons and CONS. For every registry and every parameter. Not a result of W9. *)
From Stdlib Require Import List Arith Bool Lia Permutation.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec InputSpec AdmissibleA
  AdmissibleAUnique GateA GateASound T1Admissible TheoremsA T5Admissible TheoremsT5 ViewSpec HiQSpec
  TheoremsT7 FirstFailureSpec FirstFailurePrefix FirstFailureRows FirstFailureTStart FirstFailure
  E0bReview E0bGate CheckForce CheckStatus CheckGate CheckChange E0bTheorems.
From Idris Require T5View TheoremsW6.
Import ListNotations.

(* ---------- The two units side by side ---------- *)
Lemma quote_of_a p rp e rv u h itemsb i id k q : gate_b p rp e rv u = UnitOkB h itemsb ->
  nth_error itemsb i = Some (mkItemB id k (DQb q)) -> exists items,
  gate_a p e u = UnitOk h items /\ nth_error items i = Some (mkItem id k (DQ q)).
Proof.
  intros G N. apply review_ok in G. destruct G as [items [G ->]]. exists items. split; [exact G|].
  rewrite on_items_nth in N. destruct (nth_error items i) as [[id' k' d]|]; [|easy].
  injection N as -> -> D. now apply dq_back in D as ->.
Qed.
Lemma trans_of_a p rp e rv u h itemsb i id k tr : gate_b p rp e rv u = UnitOkB h itemsb ->
  nth_error itemsb i = Some (mkItemB id k (DTb tr)) -> exists items ta j q,
  gate_a p e u = UnitOk h items /\ nth_error items i = Some (mkItem id k (DT ta)) /\
  tr = with_status ta (trb_st tr) (trb_vu tr) /\ k = KT (tr_qref ta) /\
  nth_error items j = Some (mkItem (tr_qref ta) KQ (DQ q)) /\
  nth_error itemsb j = Some (mkItemB (tr_qref ta) KQ (DQb q)) /\
  Status rp (env_policy e) rv (cc_of q ta) (env_t e) (Admitted_as (trb_st tr)) /\
  EndOK rp (env_policy e) rv (cc_of q ta) (env_t e) (tr_vu ta) (trb_vu tr).
Proof.
  intros G N. apply review_ok in G. destruct G as [items [G ->]].
  rewrite on_items_nth in N. destruct (nth_error items i) as [[id' k' d]|] eqn:I; [|easy].
  injection N as -> -> D. cbn [item_dec] in D.
  destruct d as [q|ta|w]; [discriminate| |discriminate].
  destruct (trans_basis p e u h items i _ ta G I eq_refl) as (K & j & q & J & B & _).
  cbn [review_dec] in D. rewrite B in D.
  destruct (st_b rp (env_policy e) rv (cc_of q ta) (env_t e)) as [w|st] eqn:S; [discriminate|].
  injection D as <-. exists items, ta, j, q. cbn [with_status trb_st trb_vu].
  split; [exact G|]. split; [exact I|]. split; [reflexivity|]. split; [exact K|].
  split; [exact J|]. split; [now rewrite on_items_nth, J|].
  split; [rewrite <- S; apply st_b_status|apply end_ok].
Qed.

(* ---------- T1′_b ---------- *)
Theorem T1'_with_reviews p rp e rv u h items i id k q :
  gate_b p rp e rv u = UnitOkB h items -> nth_error items i = Some (mkItemB id k (DQb q)) ->
  T1_of (fun e u => gate_b p rp e rv u) p e u h items i id k q.
Proof.
  intros G N. destruct (quote_of_a _ _ _ _ _ _ _ _ _ _ _ G N) as (la & Ga & Na).
  destruct (TheoremsW6.T1'_full p e u h la i id k q Ga Na)
    as (K & sk & ev & off & len & preq & D & S & x & I & A & B & C & Dd & E & F & Fi & Gg).
  split; [exact K|]. exists sk, ev, off, len, preq. split; [exact D|]. split; [exact S|].
  exists x. repeat (split; [assumption|]). split; [|split; [|exact Gg]].
  - intros t' T. destruct (Fi t' T) as (Fr & Pm & _). now split.
  - intros t' T. destruct e as [M Pi H O c t].
    exact (gate_b_is_stable p rp M Pi H O c t rv u h items i _ (q_vu q) G N
      (or_introl (ex_intro _ q (conj eq_refl eq_refl))) t' T).
Qed.
(* (h) The two units may differ in 𝒫_b, Π, H, O, Rv, c, t and u. *)
Theorem T1'_h_with_reviews p1 p2 rp1 rp2 e1 e2 rv1 rv2 u1 u2 h1 h2 items1 items2 i1 i2
    id1 id2 k1 k2 q1 q2 :
  gate_b p1 rp1 e1 rv1 u1 = UnitOkB h1 items1 -> nth_error items1 i1 = Some (mkItemB id1 k1 (DQb q1)) ->
  gate_b p2 rp2 e2 rv2 u2 = UnitOkB h2 items2 -> nth_error items2 i2 = Some (mkItemB id2 k2 (DQb q2)) ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  (env_m e1 = env_m e2 -> q_txt q1 = q_txt q2 /\
    (env_policy e1 = env_policy e2 -> env_t e1 = env_t e2 -> forall f ps1 ids1 ps2 ids2,
      q_page q1 = Verified f ps1 ids1 -> q_page q2 = Verified f ps2 ids2 -> ps1 = ps2)) /\
  (forall mu, entries mu = entries (env_m e1) ++ entries (env_m e2) -> K4 mu -> q_txt q1 = q_txt q2).
Proof.
  intros G1 N1 G2 N2 R A L.
  destruct (quote_of_a _ _ _ _ _ _ _ _ _ _ _ G1 N1) as (l1 & Ga1 & Na1).
  destruct (quote_of_a _ _ _ _ _ _ _ _ _ _ _ G2 N2) as (l2 & Ga2 & Na2). split.
  - intro M. now apply (T1'_h p1 p2 e1 e2 u1 u2 h1 h2 l1 l2 i1 i2 id1 id2 k1 k2 q1 q2).
  - intros mu E K. now apply (T1'_h' p1 p2 e1 e2 u1 u2 h1 h2 l1 l2 i1 i2 id1 id2 k1 k2 q1 q2 mu).
Qed.

(* ---------- T5_b (b)–(e) ---------- *)
(* The end of a translation of gate_a lies after t. *)
Lemma end_after_now p e u h items i id k ta : gate_a p e u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DT ta)) -> env_t e < tr_vu ta.
Proof.
  intros G N. destruct (T4 p e u h items G) as (sk & _ & (_ & _ & [_ Fr] & _) & _).
  destruct (T5 p e u h items G) as (Fq & Tr & _).
  destruct (Tr i id k ta N) as (j & q & (_ & _ & J & _) & _ & b & tp & r & T5e).
  destruct T5e as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vT & vD & _ & _ & LT & LD & ->).
  destruct (Fq j _ KQ _ J (ex_intro _ q eq_refl)) as (q' & Eq & _ & T1).
  injection Eq as <-. destruct T1 as (_ & _ & _ & _ & _ & _ & _ & x & _ & _ & _ & _ & _ & _ & Tf & _).
  pose proof (MinOK_future _ _ _ _ LT Fr) as A. pose proof (MinOK_future _ _ _ _ LD Fr) as B.
  pose proof (proj2 Tf) as C. cbn [tr_vu translation_req display_req rq_t] in *. lia.
Qed.
Theorem T5_b_to_e p rp e rv u h items : gate_b p rp e rv u = UnitOkB h items ->
  T5b_b (fun e u => gate_b p rp e rv u) p e u h items /\ T5b_cde p rp e rv u items.
Proof.
  intro G. split.
  - intros i id k d N [q ->]. exists q. split; [reflexivity|]. now apply T1'_with_reviews.
  - intros i id k tr N.
    destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N) as (la & ta & j & q & Ga & I & Et & K & J & Jb & S & V).
    pose proof (end_after_now _ _ _ _ _ _ _ _ _ Ga I) as Now.
    destruct (T5 p e u h la Ga) as (_ & Tr & _).
    destruct (Tr i id k ta I) as (j' & q' & (_ & L & J' & F & _ & Vq & _) & Dd & Ee).
    assert (j' = j /\ q' = q) as [-> ->].
    { pose proof (T4 p e u) as T. rewrite Ga in T.
      pose proof (admissible_items_nodup p e u h la T) as ND.
      apply (basis_unique la i (tr_qref ta) j' q' j q ND); [now split|]. split; [|exact J].
      destruct (T5View.unique_position _ _ item_pid la j' j _ _ ND J' J eq_refl). exact L. }
    destruct Ee as (b & tp & r & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & Lease).
    destruct Lease as (sk & vT & vD & D & Sk & LT & LD & Ta).
    pose proof (proj1 V) as Cap. pose proof (MinOK_future _ _ _ _ V Now) as Later.
    exists j, q. rewrite Et. cbn [with_status trb_qref trb_rev trb_aoff trb_len trb_st trb_vu].
    split; [|split; [exact Dd|]].
    + split; [exact K|]. split; [exact L|]. split; [exact Jb|]. split; [exact F|].
      split; [exact S|]. split; [split; [exact Later|exact (Nat.le_trans _ _ _ Cap Vq)]|].
      now intros [x X].
    + exists b, tp, r. repeat (split; [assumption|]). exists sk, vT, vD.
      split; [exact D|]. split; [exact Sk|]. split; [exact LT|]. split; [exact LD|]. unfold AT8b.
      cbn [with_status trb_segs trb_st trb_vu trb_qref].
      rewrite (claim_of_the_unit _ _ _ _ _ _ _ Ta : canonT q r (tr_segs ta) = cc_of q ta).
      split; [rewrite Ta; reflexivity|]. split; [exact S|].
      replace (Nat.min (Nat.min vT vD) (q_vu q)) with (tr_vu ta) by (now rewrite Ta). exact V.
Qed.

(* ---------- T5_b (f) for any list with the alignment of an admitted unit ---------- *)
Section View.
Variables (h : Header) (items : list ItemB).
Hypothesis nodup : NoDup (map ib_pid items).
Hypothesis refs : forall i p qr d, nth_error items i = Some (mkItemB p (KT qr) d) ->
  exists j d', j < i /\ nth_error items j = Some (mkItemB qr KQ d').
Hypothesis pids : forall i, In i items -> (forall q, ib_dec i = DQb q -> q_pid q = ib_pid i) /\
  (forall tr, ib_dec i = DTb tr -> trb_pid tr = ib_pid i).
Hypothesis bases : forall i id k tr, nth_error items i = Some (mkItemB id k (DTb tr)) ->
  k = KT (trb_qref tr) /\ exists j q, j < i /\
    nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) /\ trb_vu tr <= q_vu q.

(* The order in which the blocks are shown. *)
Definition shown_items : list ItemB :=
  concat (map (fun i => i :: filter (refers_to_b (ib_pid i)) items) (filter is_head_b items)).
Lemma flat_with b : flat_b (view_with_b b (UnitOkB h items)) = map b shown_items.
Proof.
  unfold flat_b, view_with_b, shown_items. cbn [snd]. rewrite concat_map, !map_map. reflexivity.
Qed.
Lemma shown_in x : In x shown_items -> In x items.
Proof.
  intro X. apply in_concat in X. destruct X as (l & L & X). apply in_map_iff in L.
  destruct L as (i & <- & I). apply filter_In in I. destruct X as [<-|X]; [exact (proj1 I)|].
  now apply filter_In in X.
Qed.
Lemma shown_perm : Permutation shown_items items.
Proof.
  unfold shown_items. rewrite T5View.perm_concat_heads.
  rewrite (T5View.perm_buckets _ _ ib_pid refers_to_b _ items
    (T5View.NoDup_map_filter _ _ _ _ _ nodup)).
  2: { intros p p' x. unfold refers_to_b. destruct (ib_kind x) as [|qr|]; try discriminate.
       destruct (id_eq_dec qr p), (id_eq_dec qr p'); try discriminate. congruence. }
  rewrite <- (T5View.perm_filter_split _ is_head_b items) at 3. apply Permutation_app_head.
  apply Permutation_refl', filter_ext_in. intros x X. cbn beta.
  destruct x as [p [|qr|g] d]; cbn [is_head_b ib_kind negb].
  - apply not_true_iff_false. intro E. apply existsb_exists in E. now destruct E as (j & _ & R).
  - apply In_nth_error in X. destruct X as (n & X). destruct (refs n p qr d X) as (j & d' & _ & J).
    apply existsb_exists. exists (mkItemB qr KQ d'). split.
    + apply filter_In. split; [exact (nth_error_In _ _ J)|reflexivity].
    + unfold refers_to_b. cbn [ib_kind ib_pid]. now destruct (id_eq_dec qr qr).
  - apply not_true_iff_false. intro E. apply existsb_exists in E. now destruct E as (j & _ & R).
Qed.
Lemma pid_shown td i : In i items ->
  pid_of_b (blk_b i) = Some (ib_pid i) /\ pid_of_b (blk_t_b td i) = Some (ib_pid i).
Proof.
  intro I. destruct (pids i I) as [Q T]. unfold blk_t_b, blk_b.
  destruct (ib_dec i) as [q|tr|w]; cbn [pid_of_b QB_of TB_of_b qb_pid tb_pid]; [| |easy].
  - rewrite (Q q eq_refl). split; [reflexivity|].
    destruct (qb_vu _ <=? td); [reflexivity|]. cbn [pid_of_b QB_of qb_pid]. now rewrite (Q q eq_refl).
  - rewrite (T tr eq_refl). split; [reflexivity|].
    destruct (tb_vu _ <=? td); [reflexivity|]. cbn [pid_of_b TB_of_b tb_pid]. now rewrite (T tr eq_refl).
Qed.
Lemma one_place (b : ItemB -> BlockB) i k k' x :
  (forall j, In j items -> pid_of_b (b j) = Some (ib_pid j)) -> nth_error shown_items k = Some i ->
  nth_error (map b shown_items) k' = Some x -> pid_of_b x = Some (ib_pid i) -> k' = k.
Proof.
  intros P K X E. rewrite nth_error_map in X.
  destruct (nth_error shown_items k') as [y|] eqn:Y; [|discriminate]. injection X as <-.
  rewrite (P y (shown_in y (nth_error_In _ _ Y))) in E. injection E as E.
  assert (NoDup (map ib_pid shown_items)) as N
    by exact (Permutation_NoDup (Permutation_map ib_pid (Permutation_sym shown_perm)) nodup).
  exact (T5View.unique_position _ _ ib_pid _ k k' i y N K Y E).
Qed.
Lemma place i : In i items -> exists k, nth_error shown_items k = Some i.
Proof. intro I. apply In_nth_error, (Permutation_in _ (Permutation_sym shown_perm)), I. Qed.
Lemma group_in b g : In g (snd (view_with_b b (UnitOkB h items))) -> exists i, In i items /\
  is_head_b i = true /\ g = (b i, map b (filter (refers_to_b (ib_pid i)) items)).
Proof.
  intro G. cbn [view_with_b snd] in G. apply in_map_iff in G. destruct G as (i & <- & I).
  apply filter_In in I. now exists i.
Qed.

Lemma view_f0 : T5b_f0 items (view_b (UnitOkB h items)).
Proof.
  unfold view_b, T5b_f0. rewrite flat_with. split; [apply Permutation_map, shown_perm|]. split.
  - intros i _. unfold blk_b. split; [now intros q ->|]. split; [|now intros w ->].
    intros tr ->. now split.
  - intros i I. destruct (place i I) as [k K]. exists k.
    split; [now rewrite nth_error_map, K|]. intros k' b.
    apply one_place; [|exact K]. intros j J. exact (proj1 (pid_shown 0 j J)).
Qed.
Lemma view_f1 : T5b_f1 items (view_b (UnitOkB h items)).
Proof.
  unfold T5b_f1. rewrite (Permutation_map pid_of_b (proj1 view_f0)), map_map.
  apply Permutation_refl', map_ext_in. intros i I. exact (proj1 (pid_shown 0 i I)).
Qed.
Lemma view_f2 : T5b_f2 items (view_b (UnitOkB h items)).
Proof.
  assert (forall g tb, In g (snd (view_b (UnitOkB h items))) -> fst g <> TBb tb) as H.
  { intros g tb G E. destruct (group_in blk_b g G) as (i & I & Hi & ->). cbn [fst] in E.
    apply In_nth_error in I. destruct I as [n I]. destruct i as [id k d]. unfold blk_b in E.
    cbn [ib_dec] in E. destruct d as [q|tr|w]; try discriminate.
    destruct (bases n id k tr I) as [-> _]. discriminate. }
  split; [exact H|]. split.
  - intros tb B. unfold flat_b in B. apply in_concat in B. destruct B as (l & L & B).
    apply in_map_iff in L. destruct L as (g & <- & G). exists g. split; [exact G|].
    destruct B as [E|B]; [|exact B]. now apply H in E.
  - intros g tb G B. destruct (group_in blk_b g G) as (i & I & _ & ->). cbn [fst snd] in *.
    apply in_map_iff in B. destruct B as (j & B & J). apply filter_In in J. destruct J as [J R].
    destruct j as [jd jk d]. unfold blk_b in B. cbn [ib_dec] in B.
    destruct d as [q|tr|w]; try discriminate. injection B as <-.
    apply In_nth_error in J. destruct J as [n J].
    destruct (bases n jd jk tr J) as (-> & m & q & _ & M & _).
    unfold refers_to_b in R. cbn [ib_kind] in R.
    destruct (id_eq_dec (trb_qref tr) (ib_pid i)) as [E|]; [|discriminate].
    assert (i = mkItemB (trb_qref tr) KQ (DQb q)) as ->
      by exact (T5View.NoDup_map_inj _ _ ib_pid items _ _ nodup I (nth_error_In _ _ M) (eq_sym E)).
    exists (mkItemB (trb_qref tr) KQ (DQb q)), q. now repeat split.
Qed.
Lemma view_f3 : T5b_f3 items (view_b (UnitOkB h items)).
Proof.
  intros b B. unfold view_b in B. rewrite flat_with in B. apply in_map_iff in B.
  destruct B as (i & <- & I). apply shown_in in I. unfold blk_b.
  destruct (ib_dec i) as [q|tr|w] eqn:D; split; intros x E; try discriminate; injection E as <-.
  - now split.
  - split; [reflexivity|]. exists i, tr. split; [exact I|]. split; [exact D|].
    split; [reflexivity|]. cbn [TB_of_b tb_label]. unfold lab_b. split.
    + now destruct (trb_st tr).
    + intro l. destruct (trb_st tr) as [|V]; split; try discriminate.
      * now intros (S & E & _).
      * intro E. injection E as <-. now exists V.
      * intros (S & E & ->). now injection E as ->.
Qed.
Lemma view_f4 : T5b_f4 items (view_b (UnitOkB h items)).
Proof.
  intros qb B. unfold view_b in B. rewrite flat_with in B. apply in_map_iff in B.
  destruct B as (i & B & I). exists i. unfold blk_b in B |- *.
  destruct (ib_dec i) as [q|tr|w]; try discriminate. injection B as <-. exists q.
  split; [now apply shown_in|]. now repeat split.
Qed.
Lemma view_f5 : T5b_f5 items (view_b (UnitOkB h items)).
Proof. unfold T5b_f5, view_b, view_with_b. cbn [snd]. rewrite map_map. reflexivity. Qed.
Lemma view_f6 : T5b_f6 items (view_b (UnitOkB h items)) (view_t_b (UnitOkB h items)).
Proof.
  intro td. split; [reflexivity|]. split; [|split].
  - unfold shape_b, view_t_b, view_b, view_with_b. cbn [snd]. rewrite !map_map. apply map_ext_in.
    intros i I. apply filter_In in I. cbn [fst snd]. rewrite !map_map.
    destruct (pid_shown td i (proj1 I)) as [-> ->]. f_equal. apply map_ext_in. intros j J.
    apply filter_In in J. now destruct (pid_shown td j (proj1 J)) as [-> ->].
  - intros i I. destruct (place i I) as [k K]. exists k. unfold view_b, view_t_b.
    rewrite !flat_with, !nth_error_map, K. cbn [option_map].
    split; [reflexivity|]. split; [|split].
    + intros k' b. apply one_place; [|exact K]. intros j J. exact (proj2 (pid_shown td j J)).
    + intros w D. unfold blk_t_b, blk_b. now rewrite D.
    + intros v [(q & D & ->)|(tr & D & ->)]; unfold blk_t_b, blk_b; rewrite D;
        cbn [QB_of qb_vu TB_of_b tb_vu]; split; intro L.
      * now rewrite (proj2 (Nat.leb_gt _ _) L).
      * now rewrite (proj2 (Nat.leb_le _ _) L).
      * now rewrite (proj2 (Nat.leb_gt _ _) L).
      * now rewrite (proj2 (Nat.leb_le _ _) L).
  - intros j tr J D. apply In_nth_error in J. destruct J as [n J]. destruct j as [jd jk d].
    cbn [ib_dec] in D. subst d. destruct (bases n jd jk tr J) as (_ & m & q & _ & M & L).
    exists (mkItemB (trb_qref tr) KQ (DQb q)), q. split; [exact (nth_error_In _ _ M)|].
    split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.
Theorem view_shows_every_element : T5b_f h items.
Proof.
  split; [reflexivity|]. split; [exact view_f0|]. split; [exact view_f1|]. split; [exact view_f2|].
  split; [exact view_f3|]. split; [exact view_f4|]. split; [exact view_f5|exact view_f6].
Qed.
End View.

Theorem T5_with_reviews p rp e rv u h items : gate_b p rp e rv u = UnitOkB h items ->
  T5b_b (fun e u => gate_b p rp e rv u) p e u h items /\ T5b_cde p rp e rv u items /\ T5b_f h items.
Proof.
  intro G. destruct (T5_b_to_e _ _ _ _ _ _ _ G) as [Fq Tr].
  split; [exact Fq|]. split; [exact Tr|].
  destruct (review_ok _ _ _ _ _ _ _ G) as [la [Ga E]].
  destruct (admissible_view_premises p e u _ h la (T4 p e u) Ga) as (ND & Rf & Pd & _).
  apply view_shows_every_element.
  - now rewrite E, on_items_pids.
  - intros i id qr d N. rewrite E, on_items_nth in N.
    destruct (nth_error la i) as [[id' k' d']|] eqn:I; [|easy]. injection N as -> -> _.
    destruct (Rf i id qr d' I) as (j & dj & L & J). exists j. eexists. split; [exact L|].
    rewrite E, on_items_nth, J. reflexivity.
  - intros [id k d] I. rewrite E in I. apply in_map_iff in I. destruct I as ([id' k' d'] & X & I).
    cbn [item_pid item_kind item_dec] in X. injection X as -> -> <-. destruct (Pd _ I) as [Pq Pt].
    cbn [ib_pid ib_dec item_pid item_dec] in *. split.
    + intros q D. apply Pq. exact (dq_back _ _ _ _ _ _ _ D).
    + intros tr D. destruct d' as [q|ta|w]; cbn [review_dec] in D; [easy| |easy].
      destruct (basis_in la (tr_qref ta)); [|easy].
      destruct (st_b _ _ _ _ _); [easy|]. injection D as <-. exact (Pt ta eq_refl).
  - intros i id k tr N. destruct (Tr i id k tr N) as (j & q & (K & L & J & _ & _ & [_ V] & _) & _).
    split; [exact K|]. now exists j, q.
Qed.

(* The label tells the protocols of V and not V itself. *)
Example two_sets_one_label : let V k := Reviewed [(mkId 50, mkId k)] in
  V 1 <> V 2 /\ lab_b (V 1) = lab_b (V 2).
Proof. split; [discriminate|reflexivity]. Qed.

(* ---------- T7_b: the view, the place of a quote ---------- *)
(* The heads of the groups and the shape are those of the unit of gate_a. *)
Lemma view_of_a p rp e rv u :
  map fst (snd (view_b (gate_b p rp e rv u))) = map iota_blk (map head (snd (view (gate_a p e u)))) /\
  shape_b (view_b (gate_b p rp e rv u)) = HiQSpec.shape (view (gate_a p e u)).
Proof.
  unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|now split].
  cbn [review]. set (f := review_dec rp (env_policy e) rv (env_t e) items).
  set (g := fun i => mkItemB (item_pid i) (item_kind i) (f (item_dec i))).
  change (on_items f items) with (map g items).
  assert (forall l, filter is_head_b (map g l) = map g (filter is_head l)) as Fh.
  { induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. rewrite IH.
    now destruct x as [? [|?|?] ?]. }
  assert (forall k l, filter (refers_to_b k) (map g l) = map g (filter (refers_to k) l)) as Fr.
  { induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. rewrite IH.
    change (refers_to_b k (g x)) with (refers_to k x). now destruct (refers_to k x). }
  assert (forall x, In x items -> is_head x = true -> blk_b (g x) = iota_blk (blk x)) as Hd.
  { intros x I H. apply In_nth_error in I. destruct I as [i I]. unfold blk_b, blk, g, f.
    cbn [ib_dec ib_pid ib_kind]. destruct (item_dec x) as [q|tr|w] eqn:D; try reflexivity.
    destruct (trans_basis p e u h items i x tr G I D) as [K _]. unfold is_head in H.
    now rewrite K in H. }
  assert (forall x, In x items -> pid_of_b (blk_b (g x)) = pid_of (blk x)) as Pd.
  { intros x I. pose proof (gate_pids p e u h items G x I) as P. apply In_nth_error in I.
    destruct I as [i I]. rewrite P. unfold blk in P. unfold blk_b, g, f. cbn [ib_dec ib_pid].
    destruct (item_dec x) as [q|tr|w] eqn:D; cbn [review_dec pid_of_b]; [exact P| |reflexivity].
    destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & _ & B & _). rewrite B.
    destruct (st_b _ _ _ _ _); [reflexivity|exact P]. }
  unfold view_b, view_with_b, view, view_with. cbn [snd]. rewrite Fh, !map_map. split.
  - apply map_ext_in. intros x I. apply filter_In in I. cbn [fst head]. now apply Hd.
  - unfold shape_b, HiQSpec.shape. cbn [snd]. rewrite !map_map. apply map_ext_in. intros x I.
    apply filter_In in I. cbn [fst snd head tail]. rewrite (Pd x (proj1 I)). f_equal.
    change (ib_pid (g x)) with (item_pid x). rewrite Fr, !map_map. apply map_ext_in. intros y J.
    apply filter_In in J. exact (Pd y (proj1 J)).
Qed.
Theorem T7_view_with_reviews p rp1 rp2 M Pi c t H1 H2 O1 O2 rv1 rv2 u1 u2 :
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  let V1 := view_b (gate_b p rp1 (mkEnv M Pi H1 O1 c t) rv1 u1) in
  let V2 := view_b (gate_b p rp2 (mkEnv M Pi H2 O2 c t) rv2 u2) in
  map fst (snd V1) = map fst (snd V2) /\ shape_b V1 = shape_b V2.
Proof.
  intros D V1 V2. destruct (T7_view p M Pi c t H1 H2 O1 O2 u1 u2 D) as [Hd Sh].
  destruct (view_of_a p rp1 (mkEnv M Pi H1 O1 c t) rv1 u1) as [A1 B1].
  destruct (view_of_a p rp2 (mkEnv M Pi H2 O2 c t) rv2 u2) as [A2 B2].
  subst V1 V2. now rewrite A1, A2, B1, B2, Hd, Sh.
Qed.
(* A quote depends on its own element of the skeleton only. *)
Theorem quote_is_local p rp M Pi H O c t rv u h items sk i id ev off len pr :
  gate_b p rp (mkEnv M Pi H O c t) rv u = UnitOkB h items -> gp_dec_sk p (sb u) = Some sk ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) -> exists x, nth_error items i = Some x /\
    ib_dec x = iota_dec (admitQ p M Pi c t id ev off len pr).
Proof.
  intros G D S. destruct (review_ok _ _ _ _ _ _ _ G) as [la [Ga ->]].
  destruct (L13_4_1 p M Pi H O c t u h la sk i id ev off len pr Ga D S) as (x & N & Dx).
  eexists. rewrite on_items_nth, N. split; [reflexivity|]. cbn [ib_dec]. rewrite Dx.
  pose proof (admitQ_dec p M Pi c t id ev off len pr _ eq_refl) as K.
  now destruct (admitQ p M Pi c t id ev off len pr).
Qed.

(* ---------- T4r_b: the exact reason ---------- *)
Lemma same_rows C C' : row_count C = row_count C' ->
  (forall k w w', Pass C k w w' <-> Pass C' k w w') ->
  (forall k w why, Fail C k w why <-> Fail C' k w why) ->
  (forall k w, Prefix C k w <-> Prefix C' k w) /\ forall why, First C why <-> First C' why.
Proof.
  intros N P F. assert (forall k w, Prefix C k w <-> Prefix C' k w) as E.
  { induction k as [|k IH]; intro w; [reflexivity|]. cbn [Prefix]. rewrite N.
    split; intros (L & v & A & B); (split; [exact L|]); exists v;
      (split; [now apply IH|now apply P]). }
  split; [exact E|]. intro why. unfold First. rewrite N.
  split; intros (k & L & w & A & B); exists k; (split; [exact L|]); exists w;
    (split; [now apply E|now apply F]).
Qed.
Lemma at1_same p pi rv t items i j qr q :
  AT1 (quotes_of (on_items (review_dec p pi rv t items) items)) i j qr q <-> AT1 items i j qr q.
Proof.
  unfold AT1, quotes_of. rewrite nth_error_map, on_items_nth.
  destruct (nth_error items j) as [[id k d]|]; [|reflexivity].
  cbn [option_map ib_pid ib_kind ib_dec item_pid item_kind item_dec].
  destruct d as [q'|tr|w]; cbn [review_dec]; [reflexivity| |].
  - split; intros [_ E]; exfalso; destruct (basis_in items (tr_qref tr)); try discriminate E;
      now destruct (st_b _ _ _ _ _).
  - split; intros [_ E]; discriminate E.
Qed.
Lemma TS_same p e payload items items' i id qr :
  (forall j q, AT1 items' i j qr q <-> AT1 items i j qr q) ->
  let C := TS p e payload items i id qr in let C' := TS p e payload items' i id qr in
  (forall k w, Prefix C' k w <-> Prefix C k w) /\ forall why, First C' why <-> First C why.
Proof.
  intros A C C'. apply same_rows; [reflexivity| |].
  - intros [|k] w w'; [|reflexivity]. destruct w; try reflexivity.
    change ((exists j q, AT1 items' i j qr q /\ w' = TBasis j q) <->
            (exists j q, AT1 items i j qr q /\ w' = TBasis j q)).
    split; intros (j & q & B & E); exists j, q; (split; [now apply A|exact E]).
  - intros [|k] w why; [|reflexivity]. destruct w; try reflexivity.
    change ((~ (exists j q, AT1 items' i j qr q) /\ why = missing_basis) <->
            (~ (exists j q, AT1 items i j qr q) /\ why = missing_basis)).
    split; intros [N E]; (split; [|exact E]); intros (j & q & B); apply N; exists j, q;
      now apply A.
Qed.
(* An admissible translation of E0a passes the ten rows, and the last data give its claim. *)
Lemma full_prefix p e payload items i id qr tr : AdmT_a p e payload items i (ST id qr) tr ->
  exists j q b tp r, Prefix (TS p e payload items i id qr) 10 (TSegments j q b tp r (tr_segs tr)) /\
    nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\ canonT q r (tr_segs tr) = cc_of q tr.
Proof.
  intros (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
  exists j, q, b, tp, r. split; [|split; [rewrite A8; exact (proj2 A1)|]].
  2: exact (claim_of_the_unit _ _ _ _ _ _ _ A8).
  assert (Prefix (TS p e payload items i id qr) 6 (TRecord j q b tp r)) as P by now apply TS5_prefix.
  destruct A6 as (Pa & Is & Es & Sg). destruct A7 as (PT & _ & PD & _).
  set (C := TS p e payload items i id qr) in *. set (w := TSegments j q b tp r (tr_segs tr)).
  assert (Prefix C 7 w) as P7.
  { apply (prefix_step C 6 (TRecord j q b tp r)); [cbn; lia|exact P|]. now exists (tr_segs tr). }
  assert (Prefix C 8 w) as P8.
  { apply (prefix_step C 7 w); [cbn; lia|exact P7|]. split; [|reflexivity].
    split; [exact Pa|]. exists src. split; [now split|exact Sg]. }
  assert (Prefix C 9 w) as P9.
  { apply (prefix_step C 8 w); [cbn; lia|exact P8|]. now split. }
  apply (prefix_step C 9 w); [cbn; lia|exact P9|]. now split.
Qed.

(* The two kinds of reasons at a place of the unit. *)
Section Place.
Variables (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit).
Variables (h : Header) (items : list Item) (i : nat) (x : Item).
Hypothesis out : gate_a p e u = UnitOk h items.
Hypothesis at_i : nth_error items i = Some x.
Let dec := review_dec rp (env_policy e) rv (env_t e) items (item_dec x).
Lemma reason_of_a w : dec = DWb (Known_a w) <-> item_dec x = DW w.
Proof.
  subst dec. destruct (item_dec x) as [q|tr|w'] eqn:D; cbn [review_dec].
  - split; discriminate.
  - destruct (trans_basis p e u h items i x tr out at_i D) as (_ & j & q & _ & B & _). rewrite B.
    split; [|discriminate]. now destruct (st_b _ _ _ _ _).
  - split; intro E; injection E as ->; reflexivity.
Qed.
Lemma reason_of_review w : dec = DWb (By_review w) <-> exists tr j q, item_dec x = DT tr /\
  nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\
  Status rp (env_policy e) rv (cc_of q tr) (env_t e) (Withheld w).
Proof.
  subst dec. pose proof (T4 p e u) as T. rewrite out in T.
  pose proof (admissible_items_nodup p e u h items T) as ND. split.
  - destruct (item_dec x) as [q|tr|w'] eqn:D; cbn [review_dec]; [discriminate| |discriminate].
    destruct (trans_basis p e u h items i x tr out at_i D) as (_ & j & q & J & B & _). rewrite B.
    pose proof (st_b_status rp (env_policy e) rv (cc_of q tr) (env_t e)) as S.
    destruct (st_b _ _ _ _ _) as [w'|st]; [|discriminate]. intro E. injection E as <-.
    now exists tr, j, q.
  - intros (tr & j & q & D & J & S). rewrite D. cbn [review_dec].
    rewrite (basis_found items j _ q ND J). apply status_ref in S. now rewrite <- S.
Qed.
End Place.

Theorem T4r_with_reviews p rp e rv u : Reasons p rp e rv u (gate_b p rp e rv u).
Proof.
  destruct (T4r p e u) as [Un It]. split.
  - intro why. unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; cbn [review]; split.
    + discriminate.
    + intros (w & _ & F). apply Un in F. discriminate F.
    + intro E. injection E as <-. exists w. split; [reflexivity|]. now apply Un.
    + intros (w' & -> & F). apply Un in F. now injection F as ->.
  - intros sk OK. destruct (It sk OK) as (h & items & G & H & AL & Obs).
    exists h, (on_items (review_dec rp (env_policy e) rv (env_t e) items) items).
    split; [unfold gate_b; now rewrite G|]. split; [exact H|]. split; [now rewrite on_items_heads|].
    intros i s S. destruct (Obs i s S) as (x & N & O). eexists. rewrite on_items_nth, N.
    split; [reflexivity|]. cbn [ib_dec].
    pose proof (T4 p e u) as T. rewrite G in T.
    pose proof (admissible_items_nodup p e u h items T) as ND.
    destruct (T h items eq_refl) as (sk' & D' & _ & _ & _ & Each).
    rewrite (proj1 OK) in D'. injection D' as <-. destruct (Each i x s N S) as (Qx & Tx & _).
    intros [w|w]; cbn [First_b].
    + rewrite (reason_of_a p rp e rv u h items i x G N w), (O w).
      destruct s as [id ev off len pr|id qr|id g b]; [reflexivity| |reflexivity].
      symmetry. apply TS_same. intros j q. apply at1_same.
    + rewrite (reason_of_review p rp e rv u h items i x G N w).
      destruct s as [id ev off len pr|id qr|id g b];
        try (split; [intros (tr & _ & _ & D & _); exact (Tx tr D)|easy]).
      pose proof (TS_same p e (pay u) items _ i id qr
        (fun j q => at1_same rp (env_policy e) rv (env_t e) items i j qr q)) as [Px _].
      split.
      * intros (tr & j & q & D & J & St).
        destruct (full_prefix _ _ _ _ _ _ _ _ (Tx tr D)) as (j' & q' & b & tp & r & P & J' & C).
        eexists. split; [apply Px, P|]. cbn [TS9b_fail]. rewrite C.
        pose proof (basis_found items j _ q ND J) as B.
        rewrite (basis_found items j' _ q' ND J') in B. injection B as ->. exact St.
      * intros (w' & P & F). apply Px in P.
        destruct (item_dec x) as [q|tr|why] eqn:D.
        -- destruct (Qx q eq_refl).
        -- destruct (full_prefix _ _ _ _ _ _ _ _ (Tx tr eq_refl)) as (j & q & b & tp & r & P' & J & C).
           assert (w' = TSegments j q b tp r (tr_segs tr)) as ->.
           { refine (prefix_unique _ _ 10 _ _ P P'). apply TS_rows; [|exact ND].
             exact (proj1 (proj1 (proj2 OK))). }
           cbn [TS9b_fail] in F. rewrite C in F. now exists tr, j, q.
        -- exfalso. apply (proj1 (T4r_item_success p e u sk h items i _ x OK G S N)) with why;
             [now exists w'|exact D].
Qed.

(* ---------- CONS ---------- *)
Theorem CONS_1 p rp e g u : reg_ppid g = policy_id (env_policy e) -> NoReports rp g (gate_a p e u) ->
  gate_b p rp e (Some g) u = iota (gate_a p e u).
Proof.
  intros P N. unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review iota]. f_equal. unfold on_items. apply map_ext_in. intros x I. f_equal.
  destruct (item_dec x) as [q|tr|w] eqn:D; [reflexivity| |reflexivity].
  apply In_nth_error in I. destruct I as [i I].
  destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & J & B & _).
  specialize (N h items i j x tr q eq_refl I D J). cbn [review_dec]. rewrite B.
  assert (Status rp (env_policy e) (Some g) (cc_of q tr) (env_t e) (Admitted_as Unreviewed_b)) as S.
  { exists g. split; [now split|]. split; intros [r A].
    - destruct A as [[w [[R C] _]] _]. exact (N w r R C).
    - destruct A as [[w [[R C] _]] _]. exact (N w r R C). }
  pose proof (end_unreviewed _ _ _ _ _ (tr_vu tr) _ S (end_ok _ _ _ _ _ _)) as E.
  apply status_ref in S. rewrite <- S, E. now destruct tr as [? ? ? ? ? ? ? [] ? ? ? ? ?].
Qed.
Theorem CONS_2 p rp e rv u : hiQ_b (gate_b p rp e rv u) = hiQ_b (iota (gate_a p e u)).
Proof. now rewrite reviews_keep_hiQ, hiQ_of_iota. Qed.
Theorem CONS_3 p rp e rv u h itemsb i y tr : gate_b p rp e rv u = UnitOkB h itemsb ->
  nth_error itemsb i = Some y -> ib_dec y = DTb tr -> trb_st tr = Unreviewed_b ->
  exists items x, gate_a p e u = UnitOk h items /\ nth_error items i = Some x /\
    y = mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x)).
Proof.
  intros G N D U. destruct y as [id k d]. cbn [ib_dec] in D. subst d.
  destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N) as (items & ta & j & q & Ga & I & E & _ & _ & _ & S & V).
  rewrite U in S. pose proof (end_unreviewed _ _ _ _ _ _ _ S V) as Vu.
  exists items, (mkItem id k (DT ta)). split; [exact Ga|]. split; [exact I|].
  cbn [item_pid item_kind item_dec iota_dec]. do 2 f_equal. rewrite E, U, Vu.
  now destruct ta as [? ? ? ? ? ? ? [] ? ? ? ? ?].
Qed.
Theorem CONS_4 p rp e rv u : OnlyTranslations (gate_a p e u) (gate_b p rp e rv u).
Proof.
  split.
  - intro why. unfold gate_b. destruct (gate_a p e u) as [h items|w]; cbn [review]; split.
    + discriminate.
    + intros (w & _ & F). discriminate F.
    + intro E. injection E as <-. now exists w.
    + intros (w' & -> & F). now injection F as ->.
  - intros h itemsb G. destruct (review_ok _ _ _ _ _ _ _ G) as [items [Ga E]].
    exists items. split; [exact Ga|]. split; [rewrite E; symmetry; apply length_map|].
    intros i y N. rewrite E, on_items_nth in N.
    destruct (nth_error items i) as [x|] eqn:I; [|discriminate]. injection N as <-.
    exists x. cbn [ib_pid ib_kind ib_dec]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [|split; [|split]].
    + intro q. split; [apply dq_back|now intros ->].
    + intros tr D.
      assert (nth_error itemsb i = Some (mkItemB (item_pid x) (item_kind x) (DTb tr))) as N
        by (rewrite E, on_items_nth, I; cbn [option_map]; now rewrite D).
      destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N)
        as (items' & ta & j & q & Ga' & I' & Et & _ & _ & _ & _ & V).
      rewrite Ga in Ga'. injection Ga' as <-. rewrite I in I'. injection I' as ->.
      exists ta. split; [reflexivity|]. split; [exact Et|exact (proj1 V)].
    + intro w. exact (reason_of_a p rp e rv u h items i x Ga I w).
    + intros w D. apply (reason_of_review p rp e rv u h items i x Ga I w) in D.
      destruct D as (tr & _ & _ & D & _). now exists tr.
Qed.

Print Assumptions T1'_with_reviews.
Print Assumptions T1'_h_with_reviews.
Print Assumptions T5_with_reviews.
Print Assumptions T7_view_with_reviews.
Print Assumptions quote_is_local.
Print Assumptions T4r_with_reviews.
Print Assumptions CONS_1.
Print Assumptions CONS_2.
Print Assumptions CONS_3.
Print Assumptions CONS_4.

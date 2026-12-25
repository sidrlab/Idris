(* W9. gate_b until the end of a decision and what a unit of it says of its quotes and translations:
   STAB_b, T1′_b (a)-(h′) and T5_b (b)-(f) of research/evidence-agent/E0B.md at the tag e0b-frozen
   (DECISION §63), for every registry and every parameter. *)
From Stdlib Require Import List Arith Bool Lia Permutation.
From Idris Require Import PolicyTypes W2Types InputSpec AdmissibleA AdmissibleAUnique GateA
  GateASound StabA T1Admissible TheoremsA T5Admissible TheoremsT5 ViewSpec ReviewSpec AdmissibleB
  ViewSpecB StatementsB T5AdmissibleB ReviewAlg ReviewRefl GateB FirstFailureRows TheoremsForce
  TheoremsStatus GateBSound.
From Idris Require T5View TheoremsW6.
Import ListNotations.

(* ---------- STAB_b ---------- *)
(* The end of an admitted translation stays the nearest one until it comes. *)
Lemma end_later p pi rv cc t t' cap v : t <= t' < v ->
  EndOK p pi rv cc t cap v -> EndOK p pi rv cc t' cap v.
Proof.
  intros T [C [L M]]. split; [exact C|]. split.
  - intros b [g [rp [H [[A X] ->]]]] B. apply L; [|lia]. exists g, rp. split; [exact H|].
    split; [split; [exact A|lia]|reflexivity].
  - destruct M as [M|[[g [rp [H [[A _] E]]]] _]]; [now left|right]. split; [|lia].
    exists g, rp. split; [exact H|]. split; [split; [exact A|lia]|exact E].
Qed.
Theorem STAB_b p pb rv e u : Stable (fun e u => gate_b p pb e rv u) e u.
Proof.
  destruct e as [M Pi H O c t]. intros h itemsb i y vu G N D t' T.
  unfold with_time. cbn [env_m env_policy env_h env_o env_c env_t] in *.
  unfold gate_b in G. apply review_ok in G. destruct G as [items [G ->]].
  rewrite on_items_nth in N. destruct (nth_error items i) as [x|] eqn:I; [|easy].
  injection N as <-. cbn [ib_dec env_policy env_t] in D.
  unfold gate_b. cbn [env_policy env_t].
  destruct (item_dec x) as [q|tr|w] eqn:Dx; cbn [dec_b] in D.
  - destruct D as [[q' [E ->]]|[tr [E _]]]; [|easy]. injection E as <-.
    destruct (STAB_a p M Pi H O c t u h items i x (q_vu q) G I
      (or_introl (ex_intro _ q (conj Dx eq_refl))) t' T) as (h' & items' & G' & Hh & N').
    exists h'. eexists. rewrite G'. split; [reflexivity|]. split; [exact Hh|].
    rewrite !on_items_nth, N', I. cbn [option_map]. now rewrite Dx.
  - destruct (trans_basis p _ u h items i x tr G I Dx) as (_ & j & q & J & B & Vq).
    rewrite B in D. destruct (st_b pb Pi rv (cc_of q tr) t) as [w|st] eqn:S;
      [destruct D as [[? [? _]]|[? [? _]]]; easy|].
    destruct D as [[q' [E _]]|[tr' [E ->]]]; [easy|]. injection E as <-.
    cbn [trb_vu with_status] in T.
    pose proof (end_ok pb Pi rv (cc_of q tr) t (tr_vu tr)) as En.
    set (v := end_b pb Pi rv (cc_of q tr) t (tr_vu tr)) in *.
    assert (v <= tr_vu tr) as Lv by exact (proj1 En).
    destruct (STAB_a p M Pi H O c t u h items i x (tr_vu tr) G I
      (or_intror (ex_intro _ tr (conj Dx eq_refl))) t' ltac:(lia)) as (h' & items' & G' & Hh & N').
    destruct (STAB_a p M Pi H O c t u h items j _ (q_vu q) G J
      (or_introl (ex_intro _ q (conj eq_refl eq_refl))) t' ltac:(lia)) as (h2 & items2 & G2 & _ & N2).
    rewrite G' in G2. injection G2 as <- <-. rewrite J in N2.
    exists h'. eexists. rewrite G'. split; [reflexivity|]. split; [exact Hh|].
    rewrite !on_items_nth, N', I. cbn [option_map]. rewrite Dx. cbn [dec_b].
    pose proof (T4 p (mkEnv M Pi H O c t') u) as T'. rewrite G' in T'.
    rewrite B, (basis_found items' j _ q (admissible_items_nodup _ _ _ _ _ T') N2), S.
    assert (st_b pb Pi rv (cc_of q tr) t' = Admitted_as st) as ->.
    { symmetry. apply status_ref. apply (status_holds_until_exp pb Pi rv (cc_of q tr) t t').
      - lia.
      - intros b (g & r & Hg & A & ->). apply Nat.lt_le_trans with v; [lia|]. apply (proj1 (proj2 En)).
        + now exists g, r.
        + exact (proj2 A).
      - apply status_ref. now symmetry. }
    now rewrite (end_unique _ _ _ _ _ _ _ _ (end_ok pb Pi rv (cc_of q tr) t' (tr_vu tr))
      (end_later _ _ _ _ _ _ _ _ T En)).
  - destruct D as [[? [? _]]|[? [? _]]]; easy.
Qed.

(* ---------- T1′_b ---------- *)
(* (a)-(g). *)
Theorem T1'_b p pb e rv u h items i id k q :
  gate_b p pb e rv u = UnitOkB h items -> nth_error items i = Some (mkItemB id k (DQb q)) ->
  T1_of (fun e u => gate_b p pb e rv u) p e u h items i id k q.
Proof.
  intros G N. destruct (quote_of_a _ _ _ _ _ _ _ _ _ _ _ G N) as (la & Ga & Na).
  destruct (TheoremsW6.T1'_full p e u h la i id k q Ga Na)
    as (K & sk & ev & off & len & preq & D & S & x & I & A & B & C & Dd & E & F & Fi & Gg).
  split; [exact K|]. exists sk, ev, off, len, preq. split; [exact D|]. split; [exact S|].
  exists x. repeat (split; [assumption|]). split; [|split; [|exact Gg]].
  - intros t' T. destruct (Fi t' T) as (Fr & Pm & _). now split.
  - exact (STAB_b p pb rv e u h items i _ (q_vu q) G N (or_introl (ex_intro _ q (conj eq_refl eq_refl)))).
Qed.
(* (h) and (h′). The two units may differ in 𝒫_b, Π, H, O, Rv, c, t and u. *)
Theorem T1'_b_h p1 p2 pb1 pb2 e1 e2 rv1 rv2 u1 u2 h1 h2 items1 items2 i1 i2
    id1 id2 k1 k2 q1 q2 :
  gate_b p1 pb1 e1 rv1 u1 = UnitOkB h1 items1 -> nth_error items1 i1 = Some (mkItemB id1 k1 (DQb q1)) ->
  gate_b p2 pb2 e2 rv2 u2 = UnitOkB h2 items2 -> nth_error items2 i2 = Some (mkItemB id2 k2 (DQb q2)) ->
  T1b_h e1 e2 q1 q2.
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
Theorem T5_b_to_e p pb e rv u h items : gate_b p pb e rv u = UnitOkB h items ->
  T5b_b (fun e u => gate_b p pb e rv u) p e u h items /\ T5b_cde p pb e rv u items.
Proof.
  intro G. split.
  - intros i id k d N [q ->]. exists q. split; [reflexivity|]. now apply T1'_b.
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
    pose proof (proj1 V) as Cap. pose proof (MinOK_future _ _ _ _ V Now) as Reachable.
    exists j, q. rewrite Et. cbn [with_status trb_qref trb_rev trb_aoff trb_len trb_st trb_vu].
    split; [|split; [exact Dd|]].
    + split; [exact K|]. split; [exact L|]. split; [exact Jb|]. split; [exact F|].
      split; [exact S|]. split; [split; [exact Reachable|exact (Nat.le_trans _ _ _ Cap Vq)]|].
      now intros [x X].
    + exists b, tp, r. repeat (split; [assumption|]). exists sk, vT, vD.
      split; [exact D|]. split; [exact Sk|]. split; [exact LT|]. split; [exact LD|]. unfold AT8b.
      cbn [with_status trb_segs trb_st trb_vu trb_qref].
      rewrite (claim_of_the_unit _ _ _ _ _ _ _ Ta : canonT q r (tr_segs ta) = cc_of q ta).
      split; [rewrite Ta; reflexivity|]. split; [exact S|].
      replace (Nat.min (Nat.min vT vD) (q_vu q)) with (tr_vu ta) by (now rewrite Ta). exact V.
Qed.

(* ---------- T5_b (f) for any list aligned like an admitted unit ---------- *)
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

(* ---------- T5_b ---------- *)
(* (a) is the types of AdmissibleB. The name T5_b is taken by the clause (b) of T5 in T5Admissible. *)
Theorem T5_b_holds p pb e rv u h items : gate_b p pb e rv u = UnitOkB h items ->
  T5b_b (fun e u => gate_b p pb e rv u) p e u h items /\ T5b_cde p pb e rv u items /\ T5b_f h items.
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
    + intros tr D. destruct d' as [q|ta|w]; cbn [dec_b] in D; [easy| |easy].
      destruct (basis_in la (tr_qref ta)); [|easy].
      destruct (st_b _ _ _ _ _); [easy|]. injection D as <-. exact (Pt ta eq_refl).
  - intros i id k tr N. destruct (Tr i id k tr N) as (j & q & (K & L & J & _ & _ & [_ V] & _) & _).
    split; [exact K|]. now exists j, q.
Qed.

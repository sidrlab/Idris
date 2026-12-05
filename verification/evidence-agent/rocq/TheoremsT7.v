(* A1-r5 §13.4: T7, Lemma 13.4.1 and T7-view for U = gate_a(𝒫; Env; u).
   Derived from the gate algorithm (GateA.v) and the §12 definitions only: no
   T4, no Admissible_a. Each target proof unfolds the definition it is about
   itself, so a mutant of hiQ, gate_a or view fails inside it
   (reviews/w6/reproduce.sh). T7 comes first: a mutant that makes the decision
   of Q read another element of the unit keeps T7 and fails Lemma 13.4.1. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types InputSpec GateA ViewSpec HiQSpec.
Import ListNotations.

(* T7. For all 𝒫, M, Π, c, t, H₁, H₂, O₁, O₂, u₁, u₂: equal dec_sk(u.sb) give
   equal hiQ. No validity premise: UnitW is included. *)
Theorem T7 : forall p M Pi c t H1 H2 O1 O2 u1 u2,
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  hiQ (gate_a p (mkEnv M Pi H1 O1 c t) u1) = hiQ (gate_a p (mkEnv M Pi H2 O2 c t) u2).
Proof.
  intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  unfold gate_a. rewrite D. cbn [env_m env_policy env_c env_t].
  destruct (gp_dec_sk p (sb u2)) as [sk|]; [|reflexivity].
  destruct (preflight p M Pi c t sk) as [w|]; [reflexivity|].
  unfold hiQ. f_equal. rewrite !map_map. apply map_ext.
  intros [id ev off len preq|id qr|id tag body]; reflexivity.
Qed.

(* Lemma 13.4.1, locality of Q: if U = UnitOk and sk.items[i] = SQ…, then
   items[i].d = admitQ(M, Π, c, t, sk.items[i]). *)
Theorem L13_4_1 : forall p M Pi H O c t u h items sk i id ev off len preq,
  gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
  gp_dec_sk p (sb u) = Some sk ->
  nth_error (sk_items sk) i = Some (SQ id ev off len preq) ->
  exists it, nth_error items i = Some it /\
    item_dec it = admitQ p M Pi c t id ev off len preq.
Proof.
  intros p M Pi H O c t u h items sk i id ev off len preq G D S.
  unfold gate_a in G. rewrite D in G. cbn [env_m env_policy env_c env_t] in G.
  destruct (preflight p M Pi c t sk) as [w|]; [discriminate G|].
  injection G as _ <-.
  rewrite nth_error_map, nth_error_map, S. cbn [option_map plan_item release_item].
  eexists. split; reflexivity.
Qed.

(* Facts on item lists used by T7-view; none of them reads view or gate_a. *)
Definition pk (i : Item) : PropId * Kind := (item_pid i, item_kind i).

Lemma map_pk_of_hi : forall l1 l2,
  map hi_item l1 = map hi_item l2 -> map pk l1 = map pk l2.
Proof.
  induction l1 as [|[p1 k1 d1] l1 IH]; intros [|[p2 k2 d2] l2] E; try discriminate E;
    [reflexivity|].
  cbn [map] in E |- *. injection E as E1 E2.
  destruct k1, k2; cbn in E1; injection E1; intros; subst; try discriminate;
    unfold pk; cbn; f_equal; apply IH; assumption.
Qed.

Lemma heads_of_hi : forall l1 l2,
  map hi_item l1 = map hi_item l2 ->
  map blk (filter is_head l1) = map blk (filter is_head l2).
Proof.
  induction l1 as [|[p1 k1 d1] l1 IH]; intros [|[p2 k2 d2] l2] E; try discriminate E;
    [reflexivity|].
  cbn [map] in E. injection E as E1 E2.
  destruct k1, k2; cbn in E1; injection E1; intros; subst; try discriminate;
    cbn [filter is_head item_kind map]; first [apply IH; assumption | f_equal; apply IH; assumption].
Qed.

Lemma tail_pids_of_pk : forall (p : PropId) l1 l2,
  map pk l1 = map pk l2 ->
  map (fun j => Some (item_pid j)) (filter (refers_to p) l1) =
  map (fun j => Some (item_pid j)) (filter (refers_to p) l2).
Proof.
  intro p. induction l1 as [|[p1 k1 d1] l1 IH]; intros [|[p2 k2 d2] l2] E;
    try discriminate E; [reflexivity|].
  cbn [map] in E. injection E as E1 E2 E3. unfold pk in E1, E2. cbn in E1, E2. subst.
  unfold refers_to. cbn [filter item_kind item_pid].
  destruct k2 as [|qr|tag]; [apply IH; exact E3| |apply IH; exact E3].
  destruct (id_eq_dec qr p); [cbn [map]; f_equal|]; apply IH; exact E3.
Qed.

Lemma groups_of_pk : forall A1 A2 l1 l2,
  map pk A1 = map pk A2 -> map pk l1 = map pk l2 ->
  map (fun i => (Some (item_pid i),
         map (fun j => Some (item_pid j)) (filter (refers_to (item_pid i)) A1)))
      (filter is_head l1) =
  map (fun i => (Some (item_pid i),
         map (fun j => Some (item_pid j)) (filter (refers_to (item_pid i)) A2)))
      (filter is_head l2).
Proof.
  intros A1 A2 l1. induction l1 as [|[p1 k1 d1] l1 IH]; intros [|[p2 k2 d2] l2] EA E;
    try discriminate E; [reflexivity|].
  cbn [map] in E. injection E as E1 E2 E3. unfold pk in E1, E2. cbn in E1, E2. subst.
  unfold is_head. cbn [filter item_kind item_pid].
  destruct k2; cbn [map]; first [apply IH; assumption | f_equal; [f_equal; apply tail_pids_of_pk; exact EA | apply IH; assumption]].
Qed.

(* The decision of an element of gate_a carries the pid of the element. *)
Lemma admitQ_dec : forall p m pi c t id ev off len preq d,
  admitQ p m pi c t id ev off len preq = d ->
  match d with DQ q => q_pid q = id | DT _ => False | DW _ => True end.
Proof.
  intros p m pi c t id ev off len preq d E. unfold admitQ in E.
  repeat (cbv zeta in E; match type of E with
    | context[match ?x with _ => _ end] => destruct x
    end);
    subst d; cbn; auto.
Qed.

Lemma admitT_dec : forall p e pay qs id qr d,
  admitT p e pay qs id qr = d ->
  match d with DQ _ => False | DT tr => tr_pid tr = id | DW _ => True end.
Proof.
  intros p e pay qs id qr d E. unfold admitT, finishT in E.
  repeat (cbv zeta in E; match type of E with
    | context[match ?x with _ => _ end] => destruct x
    end);
    subst d; cbn; auto.
Qed.

Lemma gate_pids : forall p e u h items,
  gate_a p e u = UnitOk h items ->
  forall j, In j items -> pid_of (blk j) = Some (item_pid j).
Proof.
  intros p e u h items G j J. unfold gate_a in G.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|discriminate G].
  destruct (preflight _ _ _ _ _ sk); [discriminate G|].
  injection G as _ <-. rewrite map_map in J. apply in_map_iff in J.
  destruct J as ([id ev off len preq|id qr|id tag body] & <- & _);
    unfold blk; cbn [plan_item release_item item_dec item_pid].
  - destruct (admitQ _ _ _ _ _ id ev off len preq) as [q|tr|w] eqn:A;
      apply admitQ_dec in A; cbn [pid_of QB_of qb_pid]; [now rewrite A|contradiction|reflexivity].
  - destruct (admitT _ _ _ _ id qr) as [q|tr|w] eqn:A;
      apply admitT_dec in A; cbn [pid_of TB_of tb_pid]; [contradiction|now rewrite A|reflexivity].
  - reflexivity.
Qed.

(* T7-view. Under the premises of T7 the heads of the groups of view(U₁) and
   view(U₂) agree as blocks (the same QB and WB in the same order), and so does
   shape(view U) := ⟨(pid of the head, map pid of the tail) | group⟩: the tail of
   a group follows the kinds KT of the skeleton, not the decisions of T. *)
Theorem T7_view : forall p M Pi c t H1 H2 O1 O2 u1 u2,
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  map head (snd (view (gate_a p (mkEnv M Pi H1 O1 c t) u1))) =
    map head (snd (view (gate_a p (mkEnv M Pi H2 O2 c t) u2))) /\
  HiQSpec.shape (view (gate_a p (mkEnv M Pi H1 O1 c t) u1)) =
    HiQSpec.shape (view (gate_a p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  pose proof (T7 p M Pi c t H1 H2 O1 O2 u1 u2 D) as E.
  pose proof (gate_pids p (mkEnv M Pi H1 O1 c t) u1) as P1.
  pose proof (gate_pids p (mkEnv M Pi H2 O2 c t) u2) as P2.
  destruct (gate_a p (mkEnv M Pi H1 O1 c t) u1) as [h1 items1|w1];
    destruct (gate_a p (mkEnv M Pi H2 O2 c t) u2) as [h2 items2|w2];
    cbn [hiQ] in E; try discriminate E.
  - injection E as <- E.
    specialize (P1 h1 items1 eq_refl). specialize (P2 h1 items2 eq_refl).
    unfold shape, view, view_with. cbn [snd]. rewrite !map_map. cbn [head tail].
    split; [apply heads_of_hi; exact E|].
    assert (G : forall items, (forall j, In j items -> pid_of (blk j) = Some (item_pid j)) ->
      map (fun i => (pid_of (blk i), map pid_of (map blk (filter (refers_to (item_pid i)) items))))
        (filter is_head items) =
      map (fun i => (Some (item_pid i),
             map (fun j => Some (item_pid j)) (filter (refers_to (item_pid i)) items)))
        (filter is_head items)).
    { intros items P. apply map_ext_in. intros i I. apply filter_In in I as [I _].
      rewrite (P i I), map_map. f_equal. apply map_ext_in. intros j J.
      apply filter_In in J as [J _]. exact (P j J). }
    rewrite (G items1 P1), (G items2 P2).
    apply groups_of_pk; apply map_pk_of_hi; exact E.
  - injection E as <-. split; reflexivity.
Qed.

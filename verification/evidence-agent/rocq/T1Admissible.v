(* A1-r5 §13.1, T1′ (W4). The clauses are derived from the independent relation
   Admissible_a (AdmissibleA.v) and the accepted lemmas L2.2, L3.2, L3.3, L3.8.
   No gate algorithm is imported: GateA, GateARefl and GateASound stay out of this
   module, so T1′ holds for every output that Admissible_a accepts. TheoremsA.v
   instantiates it with gate_a through T4.
   Part (f) is stated only up to t < q.vu: stability on [t, q.vu) is closed in W6
   through STAB_a (DECISION §13, PROOF_PLAN §3). *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg TextRefl
  ManifestSpec ManifestRefl BoundarySpec BoundaryRefl PolicySpec GenericSpec
  PageSpec PageRefl InputSpec AdmissibleA.
Import ListNotations.

(* Clauses of T1′ for an item ⟨pid, KQ, DQ q⟩ with skeleton element
   SQ⟨pid, ev, off, len, preq⟩ and witness entry e ∈ M.E. Each definition is the
   frozen §13.1 text of one clause; the theorem below conjoins them. *)

(* (a) e.id = ev, e is the only entry of M.E with this id, ¬RevE(Π, ev, t). *)
Definition T1_a (m : Manifest) (pi : Policy) (t : Time) (ev : EvId) (e : Entry) : Prop :=
  eid e = ev /\ (forall e', In e' (entries m) -> eid e' = ev -> e' = e) /\
  ~ RevE pi ev t.

(* (b) The relative range, the absolute range inside the entry, and rlen. *)
Definition T1_b (e : Entry) (off len : nat) (q : QuoteOut) : Prop :=
  (1 <= len /\ off + len <= length (txt e)) /\
  (base e <= q_aoff q /\ q_aoff q + len <= base e + length (txt e)) /\
  (forall L, rlen e = Some L -> q_aoff q + len <= L).

(* (c) q.txt = slice(e.txt, off, len), |q.txt| = len, valid(q.txt). *)
Definition T1_c (e : Entry) (off len : nat) (q : QuoteOut) : Prop :=
  q_txt q = slice (txt e) off len /\ length (q_txt q) = len /\ valid (q_txt q).

(* (d) Binding of the fields of q and of the header h. *)
Definition T1_d (p : GateParams) (m : Manifest) (pi : Policy) (c : RequestContext)
    (t : Time) (sk : Sk) (h : Header) (ev : EvId) (off len : nat) (e : Entry)
    (q : QuoteOut) : Prop :=
  (q_ev q = ev /\ q_off q = off /\ q_len q = len) /\
  (q_rev q = erev e /\ q_obj q = eobj e /\ q_orig q = orig e) /\
  q_aoff q = base e + off /\
  (q_kid q = gp_kid p m /\ q_ppid q = policy_id pi) /\
  h = mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t.

(* (e) BoundaryOK at both ends, and no window of an entry of M with the same
   revision that contains q.aoff or q.aoff + len answers Some false. *)
Definition T1_e (p : GateParams) (m : Manifest) (off len : nat) (e : Entry)
    (q : QuoteOut) : Prop :=
  (BoundaryOK (gp_gbw p) e off /\ BoundaryOK (gp_gbw p) e (off + len)) /\
  (forall f, In f (entries m) -> erev f = erev e ->
    (lo f <= q_aoff q <= hi f -> ask (gp_gbw p) f (q_aoff q) <> Some false) /\
    (lo f <= q_aoff q + len <= hi f ->
      ask (gp_gbw p) f (q_aoff q + len) <> Some false)).

(* (f), the W4 part: WF_K(M), Fresh(Π, t), Permitted for the citation request,
   and t < q.vu. The interval [t, q.vu) is W6 (STAB_a). *)
Definition T1_f (p : GateParams) (m : Manifest) (pi : Policy) (c : RequestContext)
    (t : Time) (e : Entry) (q : QuoteOut) : Prop :=
  (WF_K (gp_scheme p) (gp_gbw p) m /\ Fresh pi t /\
   Permitted pi (mkReq (c_subj c) (erev e) citation (c_ter c) (c_pur c) None t)) /\
  t < q_vu q.

(* (g) Page: NoClaim, Verified, TextOnly. *)
Definition T1_g (m : Manifest) (pi : Policy) (t : Time) (preq : option PageRequest)
    (e : Entry) (len : nat) (q : QuoteOut) : Prop :=
  (preq = None <-> q_page q = NoClaim) /\
  (forall f ps ids, q_page q = Verified f ps ids ->
    (exists fb, preq = Some (mkPageRequest f fb)) /\
    Covered m pi t (erev e) f (q_aoff q) len /\
    PgCoh m pi t (erev e) f (q_aoff q) len /\
    PagesRel m pi t (erev e) f (q_aoff q) len ps /\
    CanonSet (fun x y : AnchorId => id_nat x < id_nat y) ids
      (UsedSet m pi t (erev e) f (q_aoff q) len)) /\
  (forall f, q_page q = TextOnly f ->
    preq = Some (mkPageRequest f true) /\
    ~ (Covered m pi t (erev e) f (q_aoff q) len /\
       PgCoh m pi t (erev e) f (q_aoff q) len)).

(* Clause lemmas. Each takes only the AQ conditions it needs, so a weakened AQ
   makes exactly the corresponding lemma fail (reviews/w4/reproduce.sh). *)

Lemma T1_a_of_AQ1 : forall m pi t ev e,
  AQ1 m pi t ev e -> In e (entries m) /\ T1_a m pi t ev e.
Proof.
  intros m pi t ev e A1. unfold AQ1 in A1.
  destruct A1 as (I & ID & U & R).
  exact (conj I (conj ID (conj U R))).
Qed.

Lemma T1_b_of_AQ : forall s g p m pi id ev e off len q,
  WF_K s g m -> In e (entries m) -> AQ2 e off len ->
  AQ7 p m pi id ev off len e q -> T1_b e off len q.
Proof.
  intros s g p m pi id ev e off len q W I A2 A7.
  unfold AQ2 in A2. destruct A2 as [L1 L2].
  unfold AQ7 in A7. destruct A7 as (_ & _ & _ & _ & _ & _ & _ & AO & _).
  destruct W as (_ & _ & K3 & _). destruct (K3 e I) as (_ & _ & R).
  unfold T1_b. rewrite AO.
  split; [split; lia|]. split; [split; lia|].
  intros L E. specialize (R L E). unfold hi in R. lia.
Qed.

Lemma slice_middle : forall (A : Type) (y x z : list A),
  slice (y ++ x ++ z) (length y) (length x) = x.
Proof.
  intros A y x z. unfold slice. induction y as [|a y IH]; simpl.
  - induction x as [|b x IHx]; simpl; [reflexivity|]. f_equal. exact IHx.
  - exact IH.
Qed.

(* Through L2.2: the slice has length len and is valid when e.txt is (K2). *)
Lemma T1_c_of_AQ : forall m e off len q,
  K2 m -> In e (entries m) -> AQ3 e off len q -> T1_c e off len q.
Proof.
  intros m e off len q K I A3.
  unfold AQ3 in A3. destruct A3 as (y & z & E & Y & Q).
  assert (S : slice (txt e) off len = q_txt q).
  { rewrite E, <- Y, <- Q. apply slice_middle. }
  assert (B : off + len <= length (txt e)).
  { rewrite E, !length_app. lia. }
  destruct (L2_2 (txt e) off len B) as (LS & _ & V).
  unfold T1_c. rewrite <- S.
  exact (conj eq_refl (conj LS (V (proj1 (K e I))))).
Qed.

Lemma T1_d_of_AQ : forall p m pi c t sk h id ev off len e q,
  AQ7 p m pi id ev off len e q ->
  h = mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t ->
  T1_d p m pi c t sk h ev off len e q.
Proof.
  intros p m pi c t sk h id ev off len e q A7 H.
  unfold AQ7 in A7. destruct A7 as (_ & E1 & E2 & E3 & R1 & R2 & R3 & A & K & P).
  exact (conj (conj E1 (conj E2 E3)) (conj (conj R1 (conj R2 R3))
    (conj A (conj (conj K P) H)))).
Qed.

(* Second half through L3.8 at i = off and i = off + len. *)
Lemma T1_e_of_AQ : forall p m pi id ev e off len q,
  WF_K (gp_scheme p) (gp_gbw p) m -> In e (entries m) -> AQ2 e off len ->
  AQ4 p e off len -> AQ7 p m pi id ev off len e q -> T1_e p m off len e q.
Proof.
  intros p m pi id ev e off len q W I A2 A4 A7.
  unfold AQ2 in A2. destruct A2 as [_ L2].
  unfold AQ4 in A4. destruct A4 as [BL BR].
  unfold AQ7 in A7. destruct A7 as (_ & _ & _ & _ & _ & _ & _ & AO & _).
  unfold T1_e. split; [exact (conj BL BR)|].
  intros f F R. rewrite AO. split.
  - intros WIN.
    exact (L3_8 _ _ _ _ _ off W I F (eq_sym R) (ltac:(lia)) WIN BL).
  - intros WIN. replace (base e + off + len) with (base e + (off + len)) in * by lia.
    exact (L3_8 _ _ _ _ _ (off + len) W I F (eq_sym R) L2 WIN BR).
Qed.

(* t < q.vu: both minima of LeaseQOK lie strictly after t when Π is fresh. *)
Lemma MinOK_future : forall t cap (P : Time -> Prop) v,
  MinOK t cap P v -> t < cap -> t < v.
Proof.
  intros t cap P v (_ & _ & [E | [_ H]]) C; [subst v; exact C|exact H].
Qed.

Lemma LeaseQOK_future : forall pi rq ev (P : AnchorId -> Prop) v,
  Fresh pi (rq_t rq) -> LeaseQOK pi rq ev P v -> rq_t rq < v.
Proof.
  intros pi rq ev P v [_ F] (v0 & L0 & L).
  unfold LeaseOK in L0.
  exact (MinOK_future _ v0 _ v L (MinOK_future _ _ _ v0 L0 F)).
Qed.

Lemma T1_f_of_AQ : forall p m pi c t ev preq e len q,
  WF_K (gp_scheme p) (gp_gbw p) m -> Fresh pi t ->
  AQ6 pi c t e -> AQ9 m pi c t ev preq e len q -> T1_f p m pi c t e q.
Proof.
  intros p m pi c t ev preq e len q W F A6 A9.
  unfold AQ6 in A6. unfold AQ9 in A9.
  unfold T1_f. split; [exact (conj W (conj F A6))|].
  exact (LeaseQOK_future pi (citation_req c (erev e) t) ev _ (q_vu q) F A9).
Qed.

(* The three page cases of PageOK give both directions for NoClaim. *)
Lemma T1_g_of_AQ8 : forall m pi t preq e len q,
  AQ8 m pi t preq e len q -> T1_g m pi t preq e len q.
Proof.
  intros m pi t preq e len q A8. unfold AQ8 in A8. unfold T1_g.
  destruct preq as [[f0 fb]|]; cbn [PageOK requested_fac fallback] in A8.
  - destruct A8 as [(ps & ids & E & C & R & S) | (E & F & N)]; rewrite E.
    + split; [split; intro H; discriminate H|]. split.
      * intros f ps' ids' V. injection V as E1 E2 E3. subst f ps' ids'.
        exact (conj (ex_intro _ fb eq_refl) (conj (proj1 C) (conj (proj2 C) (conj R S)))).
      * intros f V. discriminate V.
    + split; [split; intro H; discriminate H|]. split.
      * intros f ps' ids' V. discriminate V.
      * intros f V. injection V as E1. subst f fb. exact (conj eq_refl N).
  - rewrite A8. split; [split; intro; reflexivity|].
    split; intros until 1; discriminate.
Qed.

(* Alignment of pid/kind pairs places an SQ at the index of every DQ. *)
Lemma aligned_index : forall items ss i item,
  map (fun x => (item_pid x, item_kind x)) items = map (fun s => (pid s, kind s)) ss ->
  nth_error items i = Some item ->
  exists s, nth_error ss i = Some s /\ pid s = item_pid item /\ kind s = item_kind item.
Proof.
  intros items ss i item M N.
  assert (E := f_equal (fun l => nth_error l i) M). cbn beta in E.
  rewrite !nth_error_map, N in E. cbn [option_map] in E.
  destruct (nth_error ss i) as [s|]; cbn [option_map] in E; [|discriminate E].
  injection E as P K. exists s. auto.
Qed.

(* T1′ for every output accepted by the independent relation. *)
Theorem T1_admissible : forall p env u out h items i id k q,
  Admissible_a p env u out ->
  out = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) ->
  k = KQ /\
  exists sk ev off len preq,
    gp_dec_sk p (sb u) = Some sk /\
    nth_error (sk_items sk) i = Some (SQ id ev off len preq) /\
    exists e, In e (entries (env_m env)) /\
      T1_a (env_m env) (env_policy env) (env_t env) ev e /\
      T1_b e off len q /\ T1_c e off len q /\
      T1_d p (env_m env) (env_policy env) (env_c env) (env_t env) sk h ev off len e q /\
      T1_e p (env_m env) off len e q /\
      T1_f p (env_m env) (env_policy env) (env_c env) (env_t env) e q /\
      T1_g (env_m env) (env_policy env) (env_t env) preq e len q.
Proof.
  intros p env u out h items i id k q ADM OUT N.
  destruct (ADM h items OUT) as (sk & DEC & AU & H & AL & IT).
  destruct (aligned_index items (sk_items sk) i _ AL N) as (s & S & SP & SK).
  destruct (IT i _ s N S) as (QQ & _ & _).
  specialize (QQ q eq_refl).
  destruct s as [id' ev off len preq|id' qr|id' tag body]; cbn [AdmQ] in QQ;
    try contradiction.
  cbn [pid kind item_pid item_kind] in SP, SK. subst id' k.
  destruct QQ as (e & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  destruct AU as (W & _ & F & _ & _).
  destruct (T1_a_of_AQ1 _ _ _ _ _ A1) as [I Ta].
  split; [reflexivity|].
  exists sk, ev, off, len, preq. split; [exact DEC|]. split; [exact S|].
  exists e. split; [exact I|]. split; [exact Ta|].
  split; [exact (T1_b_of_AQ _ _ _ _ _ _ _ _ _ _ _ W I A2 A7)|].
  split; [exact (T1_c_of_AQ _ _ _ _ _ (proj1 (proj2 W)) I A3)|].
  split; [exact (T1_d_of_AQ _ _ _ _ _ _ _ _ _ _ _ _ _ A7 H)|].
  split; [exact (T1_e_of_AQ _ _ _ _ _ _ _ _ _ W I A2 A4 A7)|].
  split; [exact (T1_f_of_AQ _ _ _ _ _ _ _ _ _ _ W F A6 A9)|].
  exact (T1_g_of_AQ8 _ _ _ _ _ _ _ A8).
Qed.

(* (h) within one M; pages additionally under one Π and t. Through L3.2 and L3.3. *)
Theorem T1_h_admissible : forall p1 p2 env1 env2 u1 u2 out1 out2 h1 h2
    items1 items2 i1 i2 id1 id2 k1 k2 q1 q2,
  Admissible_a p1 env1 u1 out1 -> out1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
  Admissible_a p2 env2 u2 out2 -> out2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
  env_m env1 = env_m env2 -> q_rev q1 = q_rev q2 ->
  q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  q_txt q1 = q_txt q2 /\
  (env_policy env1 = env_policy env2 -> env_t env1 = env_t env2 ->
   forall f ps1 ids1 ps2 ids2,
     q_page q1 = Verified f ps1 ids1 -> q_page q2 = Verified f ps2 ids2 -> ps1 = ps2).
Proof.
  intros p1 p2 env1 env2 u1 u2 out1 out2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2 q1 q2
    AD1 O1 N1 AD2 O2 N2 EM ER EA EL.
  destruct (T1_admissible _ _ _ _ _ _ _ _ _ _ AD1 O1 N1)
    as (_ & sk1 & ev1 & off1 & len1 & pr1 & _ & _ & e1 & I1 & _ & B1 & C1 & D1 & _ & F1 & G1).
  destruct (T1_admissible _ _ _ _ _ _ _ _ _ _ AD2 O2 N2)
    as (_ & sk2 & ev2 & off2 & len2 & pr2 & _ & _ & e2 & I2 & _ & B2 & C2 & D2 & _ & F2 & G2).
  destruct B1 as ((_ & L1) & _). destruct B2 as ((_ & L2) & _).
  destruct D1 as ((_ & _ & Q1) & (R1 & _) & A1 & _).
  destruct D2 as ((_ & _ & Q2) & (R2 & _) & A2 & _).
  destruct F1 as ((W & _) & _).
  rewrite <- EM in I2, G2.
  assert (Ln : len2 = len1) by congruence. rewrite Ln in *.
  assert (Re : erev e1 = erev e2) by congruence.
  split.
  - destruct C1 as (T1 & _). destruct C2 as (T2 & _). rewrite T1, T2.
    assert (S := L3_2 _ _ _ e1 e2 (q_aoff q1) len1 W I1 I2 Re).
    replace (q_aoff q1 - base e1) with off1 in S by lia.
    replace (q_aoff q1 - base e2) with off2 in S by lia.
    apply S; intros x X; lia.
  - intros EP ET f ps1 ids1 ps2 ids2 V1 V2.
    rewrite <- EP, <- ET in G2.
    destruct G1 as (_ & G1 & _). destruct G2 as (_ & G2 & _).
    destruct (G1 f ps1 ids1 V1) as (_ & _ & P1 & R1' & _).
    destruct (G2 f ps2 ids2 V2) as (_ & _ & _ & R2' & _).
    rewrite <- Re, <- EA in R2'.
    exact (L3_3 _ _ _ _ _ _ _ _ _ P1 R1' R2').
Qed.

(* K4 alone, for entries that need not lie in one well-formed manifest. *)
Lemma K4_slice_agree : forall mu e f off_e off_f n,
  K4 mu -> In e (entries mu) -> In f (entries mu) -> erev e = erev f ->
  length (cl e) <= base e -> length (cl f) <= base f ->
  off_e + n <= length (txt e) -> off_f + n <= length (txt f) ->
  base e + off_e = base f + off_f ->
  slice (txt e) off_e n = slice (txt f) off_f n.
Proof.
  intros mu e f off_e off_f n K Ie If R Ce Cf Le Lf A.
  destruct (K e f Ie If R) as (_ & _ & AT).
  destruct (L2_2 (txt e) off_e n Le) as (Se & _).
  destruct (L2_2 (txt f) off_f n Lf) as (Sf & _).
  apply list_index_ext; [congruence|].
  intros i Hi. rewrite Se in Hi. rewrite !slice_index by exact Hi.
  pose proof (at_txt e (off_e + i) Ce ltac:(lia)) as Ae.
  pose proof (at_txt f (off_f + i) Cf ltac:(lia)) as Af.
  replace (base f + (off_f + i)) with (base e + (off_e + i)) in Af by lia.
  destruct (nth_error (txt e) (off_e + i)) as [x|] eqn:X.
  2: { apply nth_error_None in X. lia. }
  destruct (nth_error (txt f) (off_f + i)) as [y|] eqn:Y.
  2: { apply nth_error_None in Y. lia. }
  f_equal. exact (AT _ _ _ Ae Af).
Qed.

(* Corollary (h′): two manifests, K4 on the union of their entries. *)
Theorem T1_h'_admissible : forall p1 p2 env1 env2 u1 u2 out1 out2 h1 h2
    items1 items2 i1 i2 id1 id2 k1 k2 q1 q2 mu,
  Admissible_a p1 env1 u1 out1 -> out1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
  Admissible_a p2 env2 u2 out2 -> out2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
  entries mu = entries (env_m env1) ++ entries (env_m env2) -> K4 mu ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  q_txt q1 = q_txt q2.
Proof.
  intros p1 p2 env1 env2 u1 u2 out1 out2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2 q1 q2 mu
    AD1 O1 N1 AD2 O2 N2 EU K ER EA EL.
  destruct (T1_admissible _ _ _ _ _ _ _ _ _ _ AD1 O1 N1)
    as (_ & sk1 & ev1 & off1 & len1 & pr1 & _ & _ & e1 & I1 & _ & B1 & C1 & D1 & _ & F1 & _).
  destruct (T1_admissible _ _ _ _ _ _ _ _ _ _ AD2 O2 N2)
    as (_ & sk2 & ev2 & off2 & len2 & pr2 & _ & _ & e2 & I2 & _ & B2 & C2 & D2 & _ & F2 & _).
  destruct B1 as ((_ & L1) & _). destruct B2 as ((_ & L2) & _).
  destruct D1 as ((_ & _ & Q1) & (R1 & _) & A1 & _).
  destruct D2 as ((_ & _ & Q2) & (R2 & _) & A2 & _).
  destruct F1 as ((W1 & _) & _). destruct F2 as ((W2 & _) & _).
  destruct (proj1 (proj2 (proj2 W1)) e1 I1) as (Cl1 & _).
  destruct (proj1 (proj2 (proj2 W2)) e2 I2) as (Cl2 & _).
  assert (Ln : len2 = len1) by congruence. rewrite Ln in *.
  destruct C1 as (T1 & _). destruct C2 as (T2 & _). rewrite T1, T2.
  apply (K4_slice_agree mu e1 e2 off1 off2 len1 K); try assumption.
  - rewrite EU. apply in_or_app. left. exact I1.
  - rewrite EU. apply in_or_app. right. exact I2.
  - congruence.
  - congruence.
Qed.

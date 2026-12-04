(* Independent review of W4 (T1′, A1-r5 §13.1). Review-only, synthetic.
   Built on top of the candidate modules at 0652fdb6a5b1f6a56be6b77f13688a81a0237d61;
   no candidate source is changed.

   Part 1 restates T1′, (h) and (h′) from the frozen text in the reviewer's own words
   (slice as take/drop of §2, StrictlySorted by indices as in §1.4, the window oracle
   called directly, a single 𝒫 as in §13, the union of (h′) as one manifest) and
   derives each restatement from the candidate theorems. This checks that the
   candidate statements are at least as strong as the reviewer's reading of §13.1.

   Part 2 (W4-R-01): Fresh and Permitted on the whole interval [t, q.vu) already
   follow from AdmUnit, AQ6, AQ7 and AQ9 through T4, without STAB_a.

   Part 3 (W4-R-03): the page clause of (h) does not need one t: under one M and
   one Π the live anchors only shrink over time, so PgCoh at the earlier moment
   fixes both page lists. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec
  PolicySpec GenericSpec PageSpec PageRefl InputSpec AdmissibleA GateA GateASound
  T1Admissible TheoremsA.
Import ListNotations.

(* ---------- Part 1: the reviewer's transcription of §13.1 ---------- *)

(* §1.4: StrictlySorted(l) :⇔ ∀ i. i + 1 < |l| → l[i] < l[i+1]. *)
Definition SortedIdx (l : list AnchorId) : Prop :=
  forall i a b, nth_error l i = Some a -> nth_error l (S i) = Some b ->
    id_nat a < id_nat b.
Definition CanonIdx (l : list AnchorId) (P : AnchorId -> Prop) : Prop :=
  SortedIdx l /\ forall x, In x l <-> P x.

Lemma sorted_idx : forall l,
  StrictlySorted (fun x y : AnchorId => id_nat x < id_nat y) l -> SortedIdx l.
Proof.
  induction l as [|x xs IH]; intros H i a b A B.
  - destruct i; discriminate A.
  - destruct xs as [|y ys].
    + destruct i as [|i]; cbn in B; [discriminate B|destruct i; discriminate B].
    + destruct H as [Hxy Hs]. destruct i as [|i].
      * cbn in A, B. injection A as <-. injection B as <-. exact Hxy.
      * cbn in A, B. exact (IH Hs i a b A B).
Qed.

(* T1′ for U = gate_a(𝒫; Env; u), clause by clause from §13.1; (f) without its
   third bullet (DECISION §13). *)
Definition SpecT1 : Prop :=
  forall p env u h items i pid kappa q,
  gate_a p env u = UnitOk h items ->
  nth_error items i = Some (mkItem pid kappa (DQ q)) ->
  kappa = KQ /\
  exists sk, gp_dec_sk p (sb u) = Some sk /\
  exists ev off len preq, nth_error (sk_items sk) i = Some (SQ pid ev off len preq) /\
  exists e, In e (entries (env_m env)) /\
  (* (a) *)
  eid e = ev /\ (forall e', In e' (entries (env_m env)) -> eid e' = ev -> e' = e) /\
  ~ RevE (env_policy env) ev (env_t env) /\
  (* (b) *)
  1 <= len /\ off + len <= length (txt e) /\
  base e <= q_aoff q /\ q_aoff q + len <= base e + length (txt e) /\
  (forall L, rlen e = Some L -> q_aoff q + len <= L) /\
  (* (c), slice(x, o, n) := take n (drop o x) *)
  q_txt q = firstn len (skipn off (txt e)) /\ length (q_txt q) = len /\ valid (q_txt q) /\
  (* (d) *)
  q_ev q = ev /\ q_off q = off /\ q_len q = len /\
  q_rev q = erev e /\ q_obj q = eobj e /\ q_orig q = orig e /\
  q_aoff q = base e + off /\
  q_kid q = gp_kid p (env_m env) /\ q_ppid q = policy_id (env_policy env) /\
  h = mkHeader (sk_uid sk) (gp_kid p (env_m env)) (policy_id (env_policy env))
        (env_c env) (env_t env) /\
  (* (e) *)
  BoundaryOK (gp_gbw p) e off /\ BoundaryOK (gp_gbw p) e (off + len) /\
  (forall e' pos, In e' (entries (env_m env)) -> erev e' = erev e ->
     (pos = q_aoff q \/ pos = q_aoff q + len) -> lo e' <= pos <= hi e' ->
     gp_gbw p (win e') (sotb e') (eotb e') (pos - lo e') <> Some false) /\
  (* (f), bullets 1 and 2 *)
  WF_K (gp_scheme p) (gp_gbw p) (env_m env) /\ Fresh (env_policy env) (env_t env) /\
  Permitted (env_policy env) (mkReq (c_subj (env_c env)) (erev e) citation
    (c_ter (env_c env)) (c_pur (env_c env)) None (env_t env)) /\
  env_t env < q_vu q /\
  (* (g) *)
  (preq = None <-> q_page q = NoClaim) /\
  (forall fac ps as_, q_page q = Verified fac ps as_ ->
     (exists fb, preq = Some (mkPageRequest fac fb)) /\
     Covered (env_m env) (env_policy env) (env_t env) (erev e) fac (q_aoff q) len /\
     PgCoh (env_m env) (env_policy env) (env_t env) (erev e) fac (q_aoff q) len /\
     PagesRel (env_m env) (env_policy env) (env_t env) (erev e) fac (q_aoff q) len ps /\
     CanonIdx as_ (UsedSet (env_m env) (env_policy env) (env_t env) (erev e) fac
       (q_aoff q) len)) /\
  (forall fac, q_page q = TextOnly fac ->
     preq = Some (mkPageRequest fac true) /\
     ~ (Covered (env_m env) (env_policy env) (env_t env) (erev e) fac (q_aoff q) len /\
        PgCoh (env_m env) (env_policy env) (env_t env) (erev e) fac (q_aoff q) len)).

Theorem independent_spec_T1 : SpecT1.
Proof.
  intros p env u h items i pid kappa q G N.
  destruct (T1' p env u h items i pid kappa q G N)
    as (K & sk & ev & off & len & preq & DEC & S & e & I & A & B & C & D & E & F & Gp).
  split; [exact K|]. exists sk. split; [exact DEC|].
  exists ev, off, len, preq. split; [exact S|]. exists e. split; [exact I|].
  destruct A as (A1 & A2 & A3).
  destruct B as ((B1 & B2) & (B3 & B4) & B5).
  destruct C as (C1 & C2 & C3).
  destruct D as ((D1 & D2 & D3) & (D4 & D5 & D6) & D7 & (D8 & D9) & D10).
  destruct E as ((E1 & E2) & E3).
  destruct F as ((F1 & F2 & F3) & F4).
  destruct Gp as (G1 & G2 & G3).
  do 3 (split; [assumption|]).
  do 5 (split; [assumption|]).
  split; [exact C1|]. do 2 (split; [assumption|]).
  do 10 (split; [assumption|]).
  split; [exact E1|]. split; [exact E2|].
  split.
  { intros e' pos Ie Re P W. destruct (E3 e' Ie Re) as (L & R).
    destruct P as [->| ->]; [exact (L W)|exact (R W)]. }
  do 4 (split; [assumption|]).
  split; [exact G1|]. split.
  - intros fac ps as_ V. destruct (G2 fac ps as_ V) as (P & Cv & Ch & Pr & (So & Mem)).
    repeat (split; [assumption|]). split; [exact (sorted_idx _ So)|exact Mem].
  - exact G3.
Qed.

(* (h): two DQ under one M, one 𝒫 (the §13 parameter), any Env and u. *)
Definition SpecH : Prop :=
  forall p env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 pid1 pid2 k1 k2 q1 q2,
  gate_a p env1 u1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem pid1 k1 (DQ q1)) ->
  gate_a p env2 u2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem pid2 k2 (DQ q2)) ->
  env_m env1 = env_m env2 ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  q_txt q1 = q_txt q2 /\
  (env_policy env1 = env_policy env2 /\ env_t env1 = env_t env2 ->
   forall fac ps1 as1 ps2 as2,
     q_page q1 = Verified fac ps1 as1 -> q_page q2 = Verified fac ps2 as2 -> ps1 = ps2).

Theorem independent_spec_h : SpecH.
Proof.
  intros p env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 pid1 pid2 k1 k2 q1 q2
    G1 N1 G2 N2 EM ER EA EL.
  destruct (T1'_h p p env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 pid1 pid2 k1 k2 q1 q2
    G1 N1 G2 N2 EM ER EA EL) as (T & P).
  split; [exact T|]. intros (EP & ET). exact (P EP ET).
Qed.

(* (h′): the union M₁.E ++ M₂.E as one manifest; K4 reads entries only. *)
Lemma K4_entries_only : forall m m', entries m = entries m' -> (K4 m <-> K4 m').
Proof. intros m m' E. unfold K4. rewrite E. reflexivity. Qed.

Definition SpecH' : Prop :=
  forall p env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 pid1 pid2 k1 k2 q1 q2,
  gate_a p env1 u1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem pid1 k1 (DQ q1)) ->
  gate_a p env2 u2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem pid2 k2 (DQ q2)) ->
  K4 (mkManifest 0 (entries (env_m env1) ++ entries (env_m env2)) []) ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  q_txt q1 = q_txt q2.

Theorem independent_spec_h' : SpecH'.
Proof.
  intros p env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 pid1 pid2 k1 k2 q1 q2
    G1 N1 G2 N2 K ER EA EL.
  exact (T1'_h' p p env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 pid1 pid2 k1 k2 q1 q2
    (mkManifest 0 (entries (env_m env1) ++ entries (env_m env2)) [])
    G1 N1 G2 N2 eq_refl K ER EA EL).
Qed.

(* ---------- Part 2: (f) on [t, q.vu) for Fresh and Permitted ---------- *)

Lemma lease_bounds : forall pi rq ev P v,
  LeaseQOK pi rq ev P v ->
  exists v0, v <= v0 /\ v0 <= iss pi + ttl pi /\
    (forall b, Chg pi rq b -> rq_t rq < b -> v0 <= b).
Proof.
  intros pi rq ev P v (v0 & (C0 & B0 & _) & (C & _ & _)).
  exists v0. exact (conj C (conj C0 B0)).
Qed.

(* No change point of the citation request lies in (t, v0): Permitted at t
   persists to every t' < v0. Only the time of the request changes. *)
Lemma permitted_until_change : forall pi s o te pu t t' v0,
  Permitted pi (mkReq s o citation te pu None t) ->
  (forall b, Chg pi (mkReq s o citation te pu None t) b -> t < b -> v0 <= b) ->
  t <= t' < v0 ->
  Permitted pi (mkReq s o citation te pu None t').
Proof.
  intros pi s o te pu t t' v0 (NO & (r & Ir & Er & Mr & (Fr & Ur) & NB) & ND) CH T.
  cbn [rq_t rq_obj] in *.
  split; [|split].
  - intros (th & Ith & Lth). cbn [rq_t rq_obj] in Lth.
    destruct (le_lt_dec th t) as [Le|Lt].
    + apply NO. exists th. split; [exact Ith|exact Le].
    + assert (X := CH th (or_intror (or_intror Ith)) Lt). lia.
  - exists r. split; [exact Ir|]. split; [exact Er|]. split; [exact Mr|]. split.
    + unfold active. cbn [rq_t]. split; [lia|].
      destruct (le_lt_dec (rule_until r) t') as [Le|Lt]; [|exact Lt].
      assert (X := CH (rule_until r)
        (or_introl (ex_intro _ r (conj Ir (conj Mr (or_intror eq_refl))))) ltac:(lia)).
      lia.
    + intros (th & Ith & Lth). cbn [rq_t] in Lth.
      destruct (le_lt_dec th t) as [Le|Lt].
      * apply NB. exists th. split; [exact Ith|exact Le].
      * assert (X := CH th (or_intror (or_introl (ex_intro _ (rule_basis r)
          (conj Ith (ex_intro _ r (conj Ir (conj Mr eq_refl))))))) Lt).
        lia.
  - intros (r' & Ir' & Er' & Mr' & (Fr' & Ur')). cbn [rq_t] in Fr', Ur'.
    destruct (le_lt_dec (rule_from r') t) as [Le|Lt].
    + apply ND. exists r'. split; [exact Ir'|]. split; [exact Er'|].
      split; [exact Mr'|]. unfold active. cbn [rq_t]. lia.
    + assert (X := CH (rule_from r')
        (or_introl (ex_intro _ r' (conj Ir' (conj Mr' (or_introl eq_refl))))) Lt).
      lia.
Qed.

Theorem independent_f_interval : forall p env u h items i pid k q,
  gate_a p env u = UnitOk h items ->
  nth_error items i = Some (mkItem pid k (DQ q)) ->
  forall t', env_t env <= t' < q_vu q ->
    Fresh (env_policy env) t' /\
    Permitted (env_policy env) (mkReq (c_subj (env_c env)) (q_rev q) citation
      (c_ter (env_c env)) (c_pur (env_c env)) None t').
Proof.
  intros p env u h items i pid k q G N t' T.
  destruct (T4 p env u h items G) as (sk & _ & AU & _ & AL & IT).
  destruct (aligned_index items (sk_items sk) i _ AL N) as (s & S & _ & _).
  destruct (IT i _ s N S) as (QQ & _ & _).
  specialize (QQ q eq_refl).
  destruct s as [id' ev off len preq|id' qr|id' tag body]; cbn [AdmQ] in QQ;
    try contradiction.
  destruct QQ as (e & _ & _ & _ & _ & _ & A6 & A7 & _ & A9).
  destruct AU as (_ & _ & (Fi & Ft) & _ & _).
  destruct A7 as (_ & _ & _ & _ & R & _). rewrite R.
  unfold AQ9 in A9. destruct (lease_bounds _ _ _ _ _ A9) as (v0 & V & Cap & CH).
  cbn [rq_t citation_req] in CH.
  split.
  - unfold Fresh. lia.
  - unfold AQ6, citation_req in A6. unfold citation_req in CH.
    apply (permitted_until_change _ _ _ _ _ _ _ v0 A6 CH). lia.
Qed.

(* ---------- Part 3: the page clause of (h) without one t ---------- *)

Lemma Live_antitone : forall m pi t1 t2 rv f a,
  t1 <= t2 -> Live m pi t2 rv f a -> Live m pi t1 rv f a.
Proof.
  intros m pi t1 t2 rv f a T (I & V & NR & R & F).
  split; [exact I|]. split; [exact V|]. split; [|exact (conj R F)].
  intros (th & Ith & L). apply NR. exists th. split; [exact Ith|lia].
Qed.

Lemma PagesRel_antitone : forall m pi t1 t2 rv f s n ps,
  t1 <= t2 -> PagesRel m pi t2 rv f s n ps -> PagesRel m pi t1 rv f s n ps.
Proof.
  intros m pi t1 t2 rv f s n ps T (gs & L & G & E).
  exists gs. split; [exact L|]. split; [|exact E].
  intros k g K. destruct (G k g K) as (a & La & Sp & Pg).
  exists a. exact (conj (Live_antitone _ _ _ _ _ _ _ T La) (conj Sp Pg)).
Qed.

Theorem independent_h_pages_any_t : forall p1 p2 env1 env2 u1 u2 h1 h2
    items1 items2 i1 i2 id1 id2 k1 k2 q1 q2,
  gate_a p1 env1 u1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
  gate_a p2 env2 u2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
  env_m env1 = env_m env2 -> env_policy env1 = env_policy env2 ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  forall f ps1 ids1 ps2 ids2,
    q_page q1 = Verified f ps1 ids1 -> q_page q2 = Verified f ps2 ids2 -> ps1 = ps2.
Proof.
  intros p1 p2 env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2 q1 q2
    G1 N1 G2 N2 EM EP ER EA EL f ps1 ids1 ps2 ids2 V1 V2.
  destruct (T1' _ _ _ _ _ _ _ _ _ G1 N1)
    as (_ & sk1 & ev1 & off1 & len1 & pr1 & _ & _ & e1 & _ & _ & _ & _ & D1 & _ & _ & P1).
  destruct (T1' _ _ _ _ _ _ _ _ _ G2 N2)
    as (_ & sk2 & ev2 & off2 & len2 & pr2 & _ & _ & e2 & _ & _ & _ & _ & D2 & _ & _ & P2).
  destruct D1 as ((_ & _ & Q1) & (R1 & _) & _).
  destruct D2 as ((_ & _ & Q2) & (R2 & _) & _).
  destruct P1 as (_ & P1 & _). destruct P2 as (_ & P2 & _).
  destruct (P1 f ps1 ids1 V1) as (_ & _ & C1 & W1 & _).
  destruct (P2 f ps2 ids2 V2) as (_ & _ & C2 & W2 & _).
  assert (Re : erev e2 = erev e1) by congruence.
  assert (Ln : len2 = len1) by congruence.
  rewrite <- EM, <- EP, Re, <- EA, Ln in C2, W2.
  destruct (le_lt_dec (env_t env1) (env_t env2)) as [T|T].
  - exact (L3_3 _ _ _ _ _ _ _ _ _ C1 W1 (PagesRel_antitone _ _ _ _ _ _ _ _ _ T W2)).
  - symmetry. exact (L3_3 _ _ _ _ _ _ _ _ _ C2 W2
      (PagesRel_antitone _ _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ T) W1)).
Qed.

Print Assumptions sorted_idx.
Print Assumptions independent_spec_T1.
Print Assumptions independent_spec_h.
Print Assumptions K4_entries_only.
Print Assumptions independent_spec_h'.
Print Assumptions lease_bounds.
Print Assumptions permitted_until_change.
Print Assumptions independent_f_interval.
Print Assumptions Live_antitone.
Print Assumptions PagesRel_antitone.
Print Assumptions independent_h_pages_any_t.

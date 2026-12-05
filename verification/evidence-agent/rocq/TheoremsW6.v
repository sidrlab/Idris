(* A1-r5 §13.1(f), third clause; the full T1′ and the full T5(b) (W6; DECISION
   §15, §16) for U = gate_a(𝒫; Env; u). Composition of the accepted T1′
   (TheoremsA.T1', W4) and T5 (TheoremsT5.T5, W5) with STAB_a (StabA.v) and the
   reviewer lemma of W4-R-01 moved below. STAB_a does not depend on this module
   (PROOF_PLAN §3; guard in reviews/w6/reproduce.sh). (h) and (h′) of T1′ are
   TheoremsA.T1'_h and TheoremsA.T1'_h'. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec
  PolicySpec GenericSpec PageSpec InputSpec AdmissibleA GateA GateASound
  T1Admissible TheoremsA T5Admissible TheoremsT5 StabA ViewSpec HiQSpec.
From Idris Require T5View.
Import ListNotations.

(* ---------- Fresh and Permitted on [t, q.vu) ----------
   Moved from reviews/w4-review/IndependentW4.v:184–245 (lease_bounds,
   permitted_until_change, independent_f_interval; W4-R-01, DECISION §15) with the
   statements and proofs unchanged; the review file stays as it is. The
   theorem is renamed f_interval. It follows from AdmUnit, AQ6, AQ7 and AQ9
   through T4, without STAB_a. *)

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

Theorem f_interval : forall p env u h items i pid k q,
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

(* ---------- T1′ with the whole of (f) ---------- *)

Definition env_at (env : Env) (t' : Time) : Env :=
  mkEnv (env_m env) (env_policy env) (env_h env) (env_o env) (env_c env) t'.

(* (f), third clause: for all t′ ∈ [t, q.vu), Fresh(Π, t′) and Permitted for the
   same citation request with the time t′, and the decision of Q does not change
   (STAB_a: the unit at t′ is UnitOk with the header of t′ and the same items[i]). *)
Definition T1_f_interval (p : GateParams) (env : Env) (u : RawUnit) (h : Header)
    (items : list Item) (i : nat) (e : Entry) (q : QuoteOut) : Prop :=
  forall t', env_t env <= t' < q_vu q ->
    Fresh (env_policy env) t' /\
    Permitted (env_policy env)
      (mkReq (c_subj (env_c env)) (erev e) citation (c_ter (env_c env)) (c_pur (env_c env))
        None t') /\
    exists h' items', gate_a p (env_at env t') u = UnitOk h' items' /\
      h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
      nth_error items' i = nth_error items i.

(* The conclusion of T1′ (§13.1) for items[i] = ⟨id, k, DQ q⟩: TheoremsA.T1'
   with the third clause of (f) next to T1_f. *)
Definition T1'_full_holds (p : GateParams) (env : Env) (u : RawUnit) (h : Header)
    (items : list Item) (i : nat) (id : PropId) (k : Kind) (q : QuoteOut) : Prop :=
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
      T1_f_interval p env u h items i e q /\
      T1_g (env_m env) (env_policy env) (env_t env) preq e len q.

Theorem T1'_full : forall p env u h items i id k q,
  gate_a p env u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) ->
  T1'_full_holds p env u h items i id k q.
Proof.
  intros p env u h items i id k q G N.
  destruct (T1' p env u h items i id k q G N)
    as (K & sk & ev & off & len & preq & D & S & e & I & A & B & C & Dd & E & F & Gg).
  split; [exact K|]. exists sk, ev, off, len, preq. split; [exact D|]. split; [exact S|].
  exists e. split; [exact I|]. split; [exact A|]. split; [exact B|]. split; [exact C|].
  split; [exact Dd|]. split; [exact E|]. split; [exact F|]. split; [|exact Gg].
  intros t' T.
  destruct (f_interval p env u h items i id k q G N t' T) as (Fr & Pm).
  destruct Dd as (_ & (R & _ & _) & _). rewrite R in Pm.
  split; [exact Fr|]. split; [exact Pm|].
  destruct env as [M Pi H O c t]. cbn [env_at env_m env_policy env_h env_o env_c env_t] in *.
  exact (STAB_a p M Pi H O c t u h items i (mkItem id k (DQ q)) (q_vu q) G N
    (or_introl (ex_intro _ q (conj eq_refl eq_refl))) t' T).
Qed.

(* ---------- T5(b) with the full T1′ ---------- *)

(* (b) is_fact(items[i].d) ⇒ items[i].d = DQ q and the full T1′ holds for q. *)
Definition T5_b_full (p : GateParams) (env : Env) (u : RawUnit) (h : Header)
    (items : list Item) : Prop :=
  forall i id k d, nth_error items i = Some (mkItem id k d) -> is_fact d ->
    exists q, d = DQ q /\ T1'_full_holds p env u h items i id k q.

Theorem T5_b_full_gate : forall p env u h items,
  gate_a p env u = UnitOk h items -> T5_b_full p env u h items.
Proof.
  intros p env u h items G i id k d N (q & ->).
  exists q. split; [reflexivity|]. exact (T1'_full p env u h items i id k q G N).
Qed.

(* T5 with the full (b): (c)–(f) are TheoremsT5.T5 (W5). *)
Theorem T5_full : forall p env u h items,
  gate_a p env u = UnitOk h items ->
  T5_b_full p env u h items /\ T5_cde p env u items /\ T5View.T5_f h items.
Proof.
  intros p env u h items G.
  destruct (T5 p env u h items G) as (_ & CDE & F).
  exact (conj (T5_b_full_gate p env u h items G) (conj CDE F)).
Qed.

(* ---------- §13.4 shape and the W5 T5View.shape ---------- *)

(* The pid of a block is the same function as T5View.block_pid, and the pair
   form of §13.4 carries exactly the information of the list head :: tail used
   by T5View.shape (W5 (f6)), so the two equalities of shapes coincide. *)
Lemma pid_of_block_pid : forall b, pid_of b = T5View.block_pid b.
Proof. intros [qb|tb|p k w|p k]; reflexivity. Qed.

Lemma shape_T5View : forall V,
  T5View.shape V = map (fun x => fst x :: snd x) (HiQSpec.shape V).
Proof.
  intros [o G]. unfold T5View.shape, HiQSpec.shape. cbn [snd fst]. rewrite map_map.
  apply map_ext. intro g. cbn [map fst snd].
  rewrite <- pid_of_block_pid. f_equal.
Qed.

Lemma shape_iff_T5View : forall V1 V2,
  HiQSpec.shape V1 = HiQSpec.shape V2 <-> T5View.shape V1 = T5View.shape V2.
Proof.
  intros V1 V2. rewrite !shape_T5View. split; [intros ->; reflexivity|].
  generalize (HiQSpec.shape V2). induction (HiQSpec.shape V1) as [|[a l] r IH];
    intros [|[b m] s] E; cbn [map] in E; try discriminate E; [reflexivity|].
  injection E as -> -> E. f_equal. apply IH. exact E.
Qed.

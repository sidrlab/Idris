(* A1-r5 §13.6, STAB_a (W6): the decision of an admitted element is stable on
   [t, vu). Derived from the gate algorithm (GateA.v) with the accepted policy
   lemmas L5.2 (PolicyRefl) and the deadline semantics of future_min; no T4, no
   Admissible_a, and none of the full T1′ (TheoremsW6), which is derived from
   STAB_a (PROOF_PLAN §3). Order of the targets for reviews/w6/reproduce.sh:
   STAB_a_Q (the decision of Q; leaseQ with the revocations of the entry and of
   the live intersecting Anchor), STAB_a_T (the decision of T; both TS8 leases),
   STAB_a (the unit). *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestAlg ManifestRefl
  GenericAlg GenericRefl OrderInstances PolicySpec PolicyAlg PolicyRefl PageAlg
  InputAlg PepAlg GateA.
Import ListNotations.

(* ---------- Deadlines and revocations ---------- *)

Lemma future_min_le_cap : forall t cap xs, future_min t cap xs <= cap.
Proof. intros t cap xs. exact (proj1 (future_min_sound t cap xs)). Qed.

Lemma future_min_below : forall t cap xs b,
  In b xs -> t < b -> future_min t cap xs <= b.
Proof. intros t cap xs b I T. exact (proj1 (proj2 (future_min_sound t cap xs)) b I T). Qed.

(* No change point lies in (t, t′]: the same minimum at t′. *)
Lemma future_min_shift : forall t t' cap xs,
  t <= t' < future_min t cap xs -> future_min t' cap xs = future_min t cap xs.
Proof.
  intros t t' cap xs [Ht Hv].
  pose proof (future_min_sound t cap xs) as (C & L & M).
  apply (MinOK_unique t' cap (fun b => In b xs)); [apply future_min_sound|].
  split; [exact C|]. split.
  - intros b I Hb. apply L; [exact I|lia].
  - destruct M as [E|(I & _)]; [left; exact E|right; split; [exact I|exact Hv]].
Qed.

Lemma lease_cap : forall pi rq, lease pi rq <= iss pi + ttl pi.
Proof. intros. apply future_min_le_cap. Qed.

(* L5.2 for a release request: eval and lease are those of t on [t, lease). *)
Lemma release_stable : forall pi c rv op prov t t',
  Fresh pi t -> t <= t' -> t' < lease pi (release_req c rv op prov t) ->
  eval pi (release_req c rv op prov t') = eval pi (release_req c rv op prov t) /\
  lease pi (release_req c rv op prov t') = lease pi (release_req c rv op prov t).
Proof. intros pi c rv op prov t t' F T L. exact (proj2 (L5_2 pi _ t t' F T L)). Qed.

Lemma revoked_mono : forall tag (xs : list (Id tag * Time)) x t t',
  revokedb xs x t = true -> t <= t' -> revokedb xs x t' = true.
Proof.
  intros tag xs x t t' R T. apply revokedb_ref in R. apply revokedb_ref.
  destruct R as (th & I & L). exists th. split; [exact I|lia].
Qed.

(* A revocation not in force at t and not before v is not in force at t′ < v. *)
Lemma revoked_later : forall tag (xs : list (Id tag * Time)) x t t' v,
  revokedb xs x t = false -> (forall b, In (x, b) xs -> t < b -> v <= b) -> t' < v ->
  revokedb xs x t' = false.
Proof.
  intros tag xs x t t' v R B V.
  destruct (revokedb xs x t') eqn:R'; [|reflexivity]. exfalso.
  apply revokedb_ref in R'. destruct R' as (th & I & L).
  destruct (le_lt_dec th t) as [Le|Lt].
  - assert (X : revokedb xs x t = true) by (apply revokedb_ref; exists th; auto).
    congruence.
  - specialize (B th I Lt). lia.
Qed.

(* The live intersecting Anchor are those of t when none of them is revoked in
   (t, t′]: Anchor outside the range, of another revision or fac, or not
   verified do not enter, and a revocation in force at t stays in force. *)
Lemma intersecting_stable : forall m pi t t' rv f s n v,
  t <= t' -> t' < v ->
  (forall a b, In a (intersecting m pi t rv f s n) -> In (aid a, b) (rva pi) -> t < b ->
    v <= b) ->
  intersecting m pi t' rv f s n = intersecting m pi t rv f s n.
Proof.
  intros m pi t t' rv f s n v T V B. unfold intersecting. apply filter_ext_in.
  intros a Ha. unfold liveb.
  destruct (verifiedb a) eqn:Ve, (id_eqb (arev a) rv) eqn:Ra, (id_eqb (fac a) f) eqn:Fa,
    (overlapsb s n a) eqn:Ov; cbn [andb negb]; rewrite ?andb_false_r, ?andb_true_r;
    try reflexivity.
  f_equal. destruct (revAb pi (aid a) t) eqn:R.
  - exact (revoked_mono _ _ _ _ _ R T).
  - apply (revoked_later _ _ _ t t' v R); [|exact V].
    intros b I Lt. apply (B a b); [|exact I|exact Lt].
    apply filter_In. split; [exact Ha|]. unfold liveb. now rewrite Ve, R, Ra, Fa, Ov.
Qed.

(* ---------- STAB_a, the decision of Q ---------- *)

(* An admitted Q keeps its decision on [t, q.vu): eval and lease of the citation
   request by L5.2; no revocation of the entry and of a live intersecting Anchor
   before leaseQ (ChgK), so lookup, RevE, cover, the Anchor list and leaseQ
   agree; the page, TextOnly included, is that of t. *)
Lemma STAB_a_Q : forall p m pi c t t' id ev off len preq q,
  Fresh pi t ->
  admitQ p m pi c t id ev off len preq = DQ q ->
  t <= t' < q_vu q ->
  admitQ p m pi c t' id ev off len preq = DQ q.
Proof.
  intros p m pi c t t' id ev off len preq q F E [T V].
  unfold admitQ in E |- *.
  destruct (lookup ev m) as [e|]; [|discriminate E].
  destruct (revEb pi (eid e) t) eqn:RE; [discriminate E|].
  destruct ((len =? 0) || (length (txt e) <? off + len)); [discriminate E|].
  destruct (boundary_failure _ _); [discriminate E|].
  destruct (negb (opt_b (id_eqb (erev e)) (c_sel c))); [discriminate E|].
  cbv zeta in E |- *.
  destruct (permission_reason (eval pi (release_req c (erev e) citation None t))) eqn:PR;
    [discriminate E|].
  destruct (page_claim m pi t (erev e) (base e + off) len preq) as [pg|] eqn:PC;
    [|discriminate E].
  injection E as <-. cbn [q_vu] in V.
  set (ids := quote_lease_anchors m pi t (erev e) (base e + off) len preq) in *.
  unfold leaseQ in V. change (rq_t (release_req c (erev e) citation None t)) with t in V.
  (* Change points of the entry and of the Anchor in ids are not before leaseQ. *)
  assert (Low : forall b, In b (chgk_times pi (eid e) ids) -> t < b ->
    future_min t (lease pi (release_req c (erev e) citation None t))
      (chgk_times pi (eid e) ids) <= b)
    by (intros; now apply future_min_below).
  assert (Cap : future_min t (lease pi (release_req c (erev e) citation None t))
      (chgk_times pi (eid e) ids) <= lease pi (release_req c (erev e) citation None t))
    by apply future_min_le_cap.
  destruct (release_stable pi c (erev e) citation None t t' F T (Nat.lt_le_trans _ _ _ V Cap))
    as [EV LE].
  assert (RE' : revEb pi (eid e) t' = false).
  { apply (revoked_later _ _ _ t t' (future_min t (lease pi (release_req c (erev e) citation None t))
      (chgk_times pi (eid e) ids)) RE); [|exact V].
    intros b I Lt. apply Low; [|exact Lt]. unfold chgk_times.
    apply in_app_iff. left. apply times_for_ref. exact I. }
  assert (PG : page_claim m pi t' (erev e) (base e + off) len preq =
               page_claim m pi t (erev e) (base e + off) len preq /\
               quote_lease_anchors m pi t' (erev e) (base e + off) len preq = ids).
  { unfold ids. destruct preq as [pr|]; [|split; reflexivity].
    assert (I : intersecting m pi t' (erev e) (requested_fac pr) (base e + off) len =
                intersecting m pi t (erev e) (requested_fac pr) (base e + off) len).
    { apply (intersecting_stable _ _ _ _ _ _ _ _ _ T V).
      intros a b Ia Ib Lt. apply Low; [|exact Lt]. unfold chgk_times.
      apply in_app_iff. right. apply in_flat_map. exists (aid a). split.
      - unfold ids, quote_lease_anchors, used. apply sort_uniq_in, in_map. exact Ia.
      - apply times_for_ref. exact Ib. }
    unfold page_claim, quote_lease_anchors, cover, used. rewrite I. split; reflexivity. }
  destruct PG as [PG LA].
  rewrite RE'. cbn [negb]. rewrite EV, PR, PG, PC, LA. do 2 f_equal.
  unfold leaseQ. change (rq_t (release_req c (erev e) citation None t')) with t'.
  change (rq_t (release_req c (erev e) citation None t)) with t.
  rewrite LE. apply future_min_shift. split; [exact T|exact V].
Qed.

(* ---------- STAB_a, the decision of T ---------- *)

Lemma rec_match_later : forall r c q t t' tp,
  rec_matchb r c q t tp = true -> t <= t' -> rec_matchb r c q t' tp = true.
Proof.
  intros r c q t t' tp R T. unfold rec_matchb, rec_bindb in *.
  rewrite !andb_true_iff in *. rewrite Nat.leb_le in *. intuition lia.
Qed.

(* An admitted T keeps its decision on [t, τ.vu): rec_top ≤ t ≤ t′; RecPol, the
   response and the segments do not read t; eval and lease of rqT and rqD by
   L5.2, as τ.vu ≤ lease(Π, rqT) and τ.vu ≤ lease(Π, rqD). *)
Lemma STAB_a_T : forall p M Pi H O c t t' id qr q tp r tr,
  Fresh Pi t ->
  finishT p (mkEnv M Pi H O c t) id qr q tp r = DT tr ->
  t <= t' < tr_vu tr ->
  finishT p (mkEnv M Pi H O c t') id qr q tp r = DT tr.
Proof.
  intros p M Pi H O c t t' id qr q tp r tr F E [T V].
  unfold finishT in E |- *. cbn [env_c env_t env_policy env_h env_m] in E |- *.
  destruct (rec_matchb r c q t tp) eqn:RM; cbn [negb] in E; [|discriminate E].
  rewrite (rec_match_later r c q t t' tp RM T). cbn [negb].
  destruct (negb (rec_polb (gp_scheme p) H r)); [discriminate E|].
  destruct (gp_parseT p (rec_resp r)) as [gs|]; [|discriminate E].
  destruct (negb (segmentsb p M q gs)); [discriminate E|].
  cbv zeta in E |- *.
  destruct (permission_reason (eval Pi (release_req c (q_rev q) translation None t))) eqn:PT;
    [discriminate E|].
  destruct (permission_reason
    (eval Pi (release_req c (q_rev q) derived_display (Some (rec_prov r)) t))) eqn:PD;
    [discriminate E|].
  injection E as <-. cbn [tr_vu] in V.
  destruct (release_stable Pi c (q_rev q) translation None t t' F T ltac:(lia)) as [ET LT].
  destruct (release_stable Pi c (q_rev q) derived_display (Some (rec_prov r)) t t' F T
    ltac:(lia)) as [ED LD].
  rewrite ET, PT, ED, PD, LT, LD. reflexivity.
Qed.

Lemma admitT_stable : forall p M Pi H O c t t' pay qs qs' id qr tr,
  Fresh Pi t ->
  admitT p (mkEnv M Pi H O c t) pay qs id qr = DT tr ->
  t <= t' < tr_vu tr ->
  find_basis qr qs' = find_basis qr qs ->
  admitT p (mkEnv M Pi H O c t') pay qs' id qr = DT tr.
Proof.
  intros p M Pi H O c t t' pay qs qs' id qr tr F E T B.
  unfold admitT in E |- *. rewrite B.
  destruct (find_basis qr qs) as [q|]; [|discriminate E].
  destruct (payload_rows id pay) as [|[x bytes] [|y rest]]; try discriminate E.
  destruct (gp_dec_tp p bytes) as [tp|]; [|discriminate E].
  cbn [env_o] in E |- *.
  destruct (record_rows (tp_proc tp) O) as [|r [|r' rest]]; try discriminate E.
  exact (STAB_a_T p M Pi H O c t t' id qr q tp r tr F E T).
Qed.

(* The Q basis of T found at t is found at t′ < q.vu: every Q row keeps its
   pid, and the first row with pid qr keeps its decision by STAB_a_Q. *)
Lemma find_basis_stable : forall p M Pi c t t' sitems qr q,
  Fresh Pi t ->
  find_basis qr (flat_map qr_row (map (plan_item p M Pi c t) sitems)) = Some q ->
  t <= t' < q_vu q ->
  find_basis qr (flat_map qr_row (map (plan_item p M Pi c t') sitems)) = Some q.
Proof.
  intros p M Pi c t t' sitems qr q F.
  induction sitems as [|s rest IH]; intros B T; [discriminate B|].
  destruct s as [id ev off len preq|id qr0|id tag body];
    cbn [map flat_map plan_item qr_row app] in B |- *; [|exact (IH B T)|exact (IH B T)].
  unfold find_basis in B |- *. cbn [find fst] in B |- *.
  destruct (id_eqb id qr); [|exact (IH B T)].
  destruct (admitQ p M Pi c t id ev off len preq) as [q0|tr|w] eqn:A; try discriminate B.
  injection B as <-. now rewrite (STAB_a_Q p M Pi c t t' id ev off len preq q0 F A T).
Qed.

(* ---------- The unit ---------- *)

Lemma preflight_fresh : forall p m pi c t sk,
  preflight p m pi c t sk = None -> Fresh pi t.
Proof.
  intros p m pi c t sk P. apply L5_6. unfold preflight in P.
  destruct (wf_K _ _ m), (wf_policy _ pi), (fresh pi t); cbn [negb] in P;
    first [reflexivity|discriminate P].
Qed.

Lemma preflight_later : forall p m pi c t t' sk,
  preflight p m pi c t sk = None -> Fresh pi t' -> preflight p m pi c t' sk = None.
Proof.
  intros p m pi c t t' sk P F. apply L5_6 in F. unfold preflight in P |- *. rewrite F.
  destruct (wf_K _ _ m), (wf_policy _ pi), (fresh pi t), (wf_c _ c), (wf_unit _ _ sk);
    cbn [negb] in P |- *; first [reflexivity|discriminate P].
Qed.

(* Outputs of admitQ and admitT: DQ only from Q with q.vu within the freshness
   of Π, DT only from T with τ.vu bounded by its Q basis and by a lease. *)
Lemma admitQ_out : forall p m pi c t id ev off len preq d,
  admitQ p m pi c t id ev off len preq = d ->
  match d with DQ q => q_vu q <= iss pi + ttl pi | DT _ => False | DW _ => True end.
Proof.
  intros p m pi c t id ev off len preq d E. unfold admitQ in E.
  repeat (cbv zeta in E; match type of E with
    | context[match ?x with _ => _ end] => destruct x
    end);
    subst d; cbn; auto.
  unfold leaseQ. etransitivity; [apply future_min_le_cap|apply lease_cap].
Qed.

Lemma admitT_out : forall p e pay qs id qr d,
  admitT p e pay qs id qr = d ->
  match d with
  | DQ _ => False
  | DT tr => exists q, find_basis qr qs = Some q /\ tr_vu tr <= q_vu q /\
      exists rq, tr_vu tr <= lease (env_policy e) rq
  | DW _ => True
  end.
Proof.
  intros p e pay qs id qr d E. unfold admitT, finishT in E.
  repeat (cbv zeta in E; match type of E with
    | context[match ?x with _ => _ end] => destruct x
    end);
    subst d; cbn; auto.
  eexists. split; [reflexivity|]. split; [apply Nat.le_min_r|].
  eexists. etransitivity; apply Nat.le_min_l.
Qed.

(* STAB_a. Let gate_a(𝒫; ⟨M,Π,H,O,c,t⟩; u) = UnitOk⟨h, items⟩ and items[i].d be
   DQ q or DT τ with the deadline vu. Then for all t′ ∈ [t, vu) gate_a with t′
   and the same other inputs is UnitOk⟨h′, items′⟩, h′ is h with the time t′,
   and items′[i] = items[i]. Nothing is claimed for DW. *)
Theorem STAB_a : forall p M Pi H O c t u h items i it vu,
  gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
  nth_error items i = Some it ->
  (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
  (exists tr, item_dec it = DT tr /\ vu = tr_vu tr) ->
  forall t', t <= t' < vu ->
    exists h' items', gate_a p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
      h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
      nth_error items' i = nth_error items i.
Proof.
  intros p M Pi H O c t u h items i it vu G N D t' T.
  unfold gate_a in G |- *. cbn [env_m env_policy env_c env_t] in G |- *.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|discriminate G].
  destruct (preflight p M Pi c t sk) as [w|] eqn:P; [discriminate G|].
  injection G as <- <-.
  pose proof (preflight_fresh _ _ _ _ _ _ P) as F.
  rewrite nth_error_map, nth_error_map in N.
  destruct (nth_error (sk_items sk) i) as [s|] eqn:S; [|discriminate N].
  injection N as <-.
  assert (Later : forall v, t' < v -> v <= iss Pi + ttl Pi ->
    preflight p M Pi c t' sk = None).
  { intros v L C. apply (preflight_later _ _ _ _ t); [exact P|].
    unfold Fresh in *. lia. }
  destruct s as [id ev off len preq|id qr|id tag body];
    cbn [plan_item release_item item_dec] in D.
  - destruct D as [(q & E & ->)|(tr & E & _)];
      pose proof (admitQ_out _ _ _ _ _ _ _ _ _ _ _ E) as X; cbn in X; [|contradiction].
    rewrite (Later (q_vu q) (proj2 T) X).
    do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
    rewrite !nth_error_map, S. cbn [option_map plan_item release_item].
    now rewrite (STAB_a_Q p M Pi c t t' id ev off len preq q F E T), E.
  - destruct D as [(q & E & _)|(tr & E & ->)];
      pose proof (admitT_out _ _ _ _ _ _ _ E) as X; cbn in X; [contradiction|].
    destruct X as (q & B & Vq & rq & Vl).
    rewrite (Later (tr_vu tr) (proj2 T) (Nat.le_trans _ _ _ Vl (lease_cap Pi rq))).
    do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
    rewrite !nth_error_map, S. cbn [option_map plan_item release_item].
    assert (B' := find_basis_stable p M Pi c t t' (sk_items sk) qr q F B ltac:(lia)).
    rewrite (admitT_stable p M Pi H O c t t' (pay u) _ _ id qr tr F E T); [now rewrite E|].
    now rewrite B, B'.
  - destruct D as [(q & E & _)|(tr & E & _)]; discriminate E.
Qed.

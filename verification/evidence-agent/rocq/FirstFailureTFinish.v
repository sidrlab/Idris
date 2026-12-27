(* W13, T4r. Translation from TS6 through the two TS8 requests, A1-r5 §10.3. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec PolicySpec AdmissibleA
  FirstFailureSpec FirstFailurePrefix FirstFailureRows FirstFailureG FirstFailureQ
  FirstFailureTStart PepAlg PepRefl PolicyAlg PolicyRefl GateA GateASound T1Admissible.

(* TS5 has already passed for this record. Replaying it in finishT
   requires only the six rows of the prefix, with no assumption on gs. *)
Lemma finishT_trace : forall p e payload items i id qr j q b tp r,
  K1 (env_m e) ->
  let C := TS p e payload items i id qr in
  Prefix C 6 (TRecord j q b tp r) ->
  match finishT p e id qr q tp r with
  | DW why => First C why
  | _ => Success C
  end.
Proof.
  intros p e payload items i id qr j q b tp r K C P.
  destruct (proj1 (TS5_prefix p e payload items i id qr j q b tp r) P)
    as (_ & _ & _ & [BIND HIST] & LANG).
  pose proof (proj2 (L8_1_match r (env_c e) q (env_t e) tp) (conj BIND LANG)) as M.
  apply L8_1_pol in HIST. unfold finishT. rewrite M, HIST.
  (* TS6. Only a successful parse supplies the segments for TS7. *)
  destruct (gp_parseT p (rec_resp r)) as [gs|] eqn:PAR.
  2: { apply (first_at C 6 (TRecord j q b tp r));
         [cbn [C row_count TS]; lia|exact P|now split]. }
  set (w := TSegments j q b tp r gs).
  assert (P7 : Prefix C 7 w).
  { apply (prefix_step C 6 (TRecord j q b tp r));
      [cbn [C row_count TS]; lia|exact P|now exists gs]. }
  (* TS7. K1 identifies the entry for all q.off + g.off checks. *)
  destruct (segmentsb p (env_m e) q gs) eqn:SEG.
  2: { apply (first_at C 7 w); [cbn [C row_count TS]; lia|exact P7|].
       split; [now apply (false_ref _ _ (segments_ok_ref _ _ _ _ K))|reflexivity]. }
  assert (P8 : Prefix C 8 w).
  { apply (prefix_step C 7 w); [cbn [C row_count TS]; lia|exact P7|].
    split; [now apply (segments_ok_ref _ _ _ _ K)|reflexivity]. }
  (* TS8a. A refusal here needs no fact about the provider's right. *)
  destruct (permission_reason (eval (env_policy e)
    (release_req (env_c e) (q_rev q) translation None (env_t e)))) as [why|] eqn:TR.
  { apply (first_at C 8 w); [cbn [C row_count TS]; lia|exact P8|].
    exact (proj1 (permission_fail_ref w _ _ why) TR). }
  assert (P9 : Prefix C 9 w).
  { apply (prefix_step C 8 w); [cbn [C row_count TS]; lia|exact P8|].
    exact (proj1 (permission_pass_ref w _ _) TR). }
  (* TS8b. Use the same current policy and the provider of r. *)
  destruct (permission_reason (eval (env_policy e)
    (release_req (env_c e) (q_rev q) derived_display (Some (rec_prov r)) (env_t e))))
    as [why|] eqn:DISPLAY.
  { apply (first_at C 9 w); [cbn [C row_count TS]; lia|exact P9|].
    exact (proj1 (permission_fail_ref w _ _ why) DISPLAY). }
  exists w. apply (prefix_step C 9 w); [cbn [C row_count TS]; lia|exact P9|].
  exact (proj1 (permission_pass_ref w _ _) DISPLAY).
Qed.

(* The earlier basis and the observed decision belong to the same items.
   Determinacy turns both parts of the trace into an iff for every code. *)
Theorem T4r_T : forall p e u sk h items i id qr,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  exists d, nth_error items i = Some (mkItem id (KT qr) d) /\
    ItemObservation (TS p e (pay u) items i id qr) d.
Proof.
  intros p e u sk h items i id qr OK OUT POS.
  destruct (T4r_T_prefix p e u sk h items i id qr OK OUT POS) as (d & SLOT & TRACE).
  exists d. split; [exact SLOT|].
  destruct (item_outcome p e u sk h items i _ OK OUT POS) as (_ & ROWS & _).
  apply observation_of_trace; [exact ROWS|].
  destruct TRACE as [(k & w & why & B & P & F & ->)|(j & q & b & tp & r & P & ->)].
  - apply (first_at _ k w); [cbn [row_count TS]; lia|exact P|exact F].
  - exact (finishT_trace p e (pay u) items i id qr j q b tp r (proj1 (proj1 (proj2 OK))) P).
Qed.

(* TS8b is reachable exactly after Allow on TS8a. This distinguishes the
   two rows even if both requests, taken separately, fail with the same code. *)
Corollary TS8_codes : forall p e u sk h items i id qr j q b tp r gs,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  let C := TS p e (pay u) items i id qr in
  let w := TSegments j q b tp r gs in
  let rqT := translation_req (env_c e) (q_rev q) (env_t e) in
  let rqD := display_req (env_c e) (q_rev q) (rec_prov r) (env_t e) in
  Prefix C 8 w ->
  (forall v, Prefix C 9 v <-> EvalResult (env_policy e) rqT Allow /\ v = w) /\
  (forall why, nth_error items i = Some (mkItem id (KT qr) (DW why)) <->
    row_fail (permission_row w (env_policy e) rqT) why \/
    (EvalResult (env_policy e) rqT Allow /\ row_fail (permission_row w (env_policy e) rqD) why)).
Proof.
  intros p e u sk h items i id qr j q b tp r gs OK OUT POS C w rqT rqD P8.
  destruct (item_outcome p e u sk h items i _ OK OUT POS) as (_ & ROWS & _).
  assert (REACH : forall v, Prefix C 9 v <-> EvalResult (env_policy e) rqT Allow /\ v = w).
  { intro v. split.
    - intros (_ & x & P & A). rewrite (prefix_unique C ROWS 8 x w P P8) in A. exact A.
    - intro A. apply (prefix_step C 8 w); [cbn [C row_count TS]; lia|exact P8|exact A]. }
  split; [exact REACH|]. intro why.
  destruct (T4r_T p e u sk h items i id qr OK OUT POS) as (d & SLOT & OBS).
  rewrite SLOT.
  assert (E : Some (mkItem id (KT qr) d) = Some (mkItem id (KT qr) (DW why)) <->
              d = DW why) by (split; congruence).
  rewrite E, (OBS why). split.
  - intros (k & B & v & P & F).
    destruct (Nat.lt_ge_cases k 8) as [LT|GE].
    { contradiction (fail_stops C ROWS k v why P F 8 w LT P8). }
    cbn [row_count TS] in B. assert (k = 8 \/ k = 9) as [-> | ->] by lia.
    + rewrite (prefix_unique C ROWS 8 v w P P8) in F. now left.
    + apply REACH in P as [A ->]. right. now split.
  - intros [F|[A F]].
    + apply (first_at C 8 w); [cbn [C row_count TS]; lia|exact P8|exact F].
    + apply (first_at C 9 w); [cbn [C row_count TS]; lia|apply REACH; now split|exact F].
Qed.

(* T4r-01. For an actual DQ, AQ1 and AQ7 supply the TS7 entry.
   AQ6 and AQ7 exclude object revocation at the time of both TS8 requests. *)
Lemma DQ_release_facts : forall p e u h items j id k q,
  gate_a p e u = UnitOk h items ->
  nth_error items j = Some (mkItem id k (DQ q)) ->
  (exists x, EntryAt (env_m e) (q_ev q) x) /\
  ~ RevO (env_policy e) (q_rev q) (env_t e).
Proof.
  intros p e u h items j id k q OUT DQj.
  destruct (GateASound.T4 p e u h items OUT) as (sk & _ & _ & _ & AL & IT).
  destruct (aligned_index items _ j _ AL DQj) as (s & POS & _).
  pose proof (proj1 (IT j _ s DQj POS) q eq_refl) as Q.
  destruct s; cbn [AdmQ] in Q; try contradiction.
  destruct Q as (x & (IN & ID & _) & _ & _ & _ & _ & PERM &
                 (_ & EV & _ & _ & REV & _) & _).
  rewrite EV, REV. split; [exists x; now split|exact (proj1 PERM)].
Qed.

(* At either request on the actual basis, Deny Revoked can only come
   from an applicable Allow whose basis has been revoked. *)
Corollary TS8_revoked : forall p e u h items i j qr q,
  gate_a p e u = UnitOk h items -> AT1 items i j qr q ->
  forall op provider,
  let pi := env_policy e in
  let rq := release_req (env_c e) (q_rev q) op provider (env_t e) in
  EvalResult pi rq (Deny Revoked) <->
    ~ (exists a, LiveDeny pi a rq) /\ ~ (exists a, LiveAllow pi a rq) /\
      (exists a, RevokedAllow pi a rq).
Proof.
  intros p e u h items i j qr q OUT [_ DQj] op provider pi rq.
  pose proof (proj2 (DQ_release_facts p e u h items j qr KQ q OUT DQj)) as LIVE.
  change (~ RevO pi (rq_obj rq) (rq_t rq)) in LIVE.
  cbn [EvalResult]. tauto.
Qed.

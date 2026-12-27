(* W13, T4r. Quotation and unsupported slots, A1-r5 §§4.2, 9.2, 10.2, 10.4. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec BoundarySpec
  PolicySpec AdmissibleA FirstFailureSpec FirstFailurePrefix FirstFailureRows
  FirstFailureG ManifestAlg ManifestRefl BoundaryAlg BoundaryRefl PolicyAlg
  PolicyRefl PageAlg PageRefl GateA GateARefl GateANegative TheoremsT7.
Import ListNotations PrefixNotations.

(* For a computed decision it suffices to exhibit the reached failure or
   a full prefix. Determinacy then rules out every other Reason. *)
Lemma observation_of_trace : forall C d, Determinate C ->
  (match d with DW why => First C why | _ => Success C end) ->
  ItemObservation C d.
Proof.
  intros C [q|tr|code] rows H why; split.
  - discriminate.
  - intro F. contradiction (success_no_first C rows H why F).
  - discriminate.
  - intro F. contradiction (success_no_first C rows H why F).
  - intro E. now injection E as <-.
  - intro F. now rewrite (first_unique C rows code why H F).
Qed.

(* QS3. A definite No wins even if the absolute position is attested.
   When the oracle is silent, L4_1 identifies exactly the attested Yes. *)
Lemma bstat_no : forall g x a,
  bstat g x a = BNo <-> boundary_oracle g x a = Some false.
Proof.
  intros g x a. unfold bstat.
  destruct (boundary_oracle g x a) as [[|]|]; [..|destruct (existsb _ _)];
    split; congruence.
Qed.

Lemma bstat_unknown : forall g x a,
  bstat g x a = BUnk <->
  boundary_oracle g x a = None /\ ~ In (base x + a) (att x).
Proof.
  intros g x a.
  assert (U : bstat g x a = BUnk <-> bstat g x a <> BNo /\ bstat g x a <> BYes)
    by (destruct (bstat g x a); intuition congruence).
  rewrite U, bstat_no, L4_1. unfold BoundaryOK.
  destruct (boundary_oracle g x a) as [[|]|]; intuition congruence.
Qed.

Lemma endpoint_pair : forall (P : nat -> Prop) l r,
  (exists a, In a [l; r] /\ P a) <-> P l \/ P r.
Proof.
  intros P l r. split.
  - intros (a & [<-|[<-|[]]] & H); auto.
  - intros [H|H]; [exists l|exists r]; cbn; auto.
Qed.

(* Both orders of No and Unk give bad_span. The absence of No is
   a condition of the second equivalence, even for an unknown left end. *)
Lemma QS3_codes : forall p x off len,
  let failure := boundary_failure (bstat (gp_gbw p) x off)
                                  (bstat (gp_gbw p) x (off + len)) in
  (failure = Some bad_span <-> NoEndpoint p x off len) /\
  (failure = Some unverified_boundary <->
    ~ NoEndpoint p x off len /\ UnknownEndpoint p x off len) /\
  (failure = None <-> ~ NoEndpoint p x off len /\ ~ UnknownEndpoint p x off len).
Proof.
  intros p x off len. cbn zeta. unfold NoEndpoint, UnknownEndpoint.
  rewrite !endpoint_pair, <- !bstat_no, <- !bstat_unknown.
  destruct (bstat (gp_gbw p) x off), (bstat (gp_gbw p) x (off + len));
    cbn [boundary_failure]; intuition congruence.
Qed.

(* QS5 and both TS8 requests use the same four policy outcomes. *)
Lemma permission_pass_ref : forall w pi rq,
  permission_reason (eval pi rq) = None <-> row_pass (permission_row w pi rq) w.
Proof.
  intros. rewrite release_result_ref. cbn [ReleaseResult row_pass permission_row]. tauto.
Qed.

Lemma permission_fail_ref : forall w pi rq why,
  permission_reason (eval pi rq) = Some why <-> row_fail (permission_row w pi rq) why.
Proof.
  intros. cbn [row_fail permission_row]. rewrite <- !eval_result_ref.
  destruct (eval pi rq) as [|[|]|]; cbn [permission_reason]; intuition congruence.
Qed.

(* Keep one prefix P. Each step leaves only the current Pass or Fail
   obligation, with its input witness and index fixed by P. *)
Local Ltac advance_Q P x :=
  lazymatch type of P with
  | Prefix ?C ?k ?w =>
      let H := fresh "next" in
      assert (H : Prefix C (S k) (QEntry x));
      [ apply (prefix_step C k w); [cbn [row_count QS]; lia|exact P|]
      | clear P; rename H into P ]
  end.

Local Ltac stop_Q P :=
  lazymatch type of P with
  | Prefix ?C ?k ?w =>
      apply (first_at C k w); [cbn [row_count QS]; lia|exact P|]
  end.

Lemma admitQ_observation : forall p e id ev off len preq,
  K1 (env_m e) ->
  ItemObservation (QS p e ev off len preq)
    (admitQ p (env_m e) (env_policy e) (env_c e) (env_t e) id ev off len preq).
Proof.
  intros p e id ev off len preq K.
  apply observation_of_trace; [now apply QS_rows|].
  assert (P : Prefix (QS p e ev off len preq) 0 Start) by reflexivity.
  unfold admitQ.
  (* QS1a–b. Use the id of the very entry found by lookup. *)
  destruct (lookup ev (env_m e)) as [x|] eqn:L.
  2: { stop_Q P. split; [|reflexivity]. intros [x A].
       apply (lookup_entry _ _ _ K) in A. congruence. }
  apply (lookup_entry _ _ _ K) in L.
  advance_Q P x. { now exists x. }
  rewrite (proj2 L).
  destruct (revEb (env_policy e) ev (env_t e)) eqn:REV.
  { stop_Q P. split; [now apply revEb_ref|reflexivity]. }
  advance_Q P x.
  { split; [now apply (false_ref _ _ (revEb_ref _ _ _))|reflexivity]. }
  (* QS2. No boundary or permission premise is needed for bad_span. *)
  destruct ((len =? 0) || (length (txt x) <? off + len)) eqn:B.
  { rewrite orb_true_iff, Nat.eqb_eq, Nat.ltb_lt in B. stop_Q P. now split. }
  rewrite orb_false_iff, Nat.eqb_neq, Nat.ltb_ge in B.
  advance_Q P x. { split; [unfold AQ2; lia|reflexivity]. }
  (* QS3a–b. Advance past both endpoints before testing the context. *)
  destruct (QS3_codes p x off len) as (NO & UNK & YES).
  destruct (endpoint_cases p x off len) as [NC UC].
  destruct NC as [N|N].
  { rewrite (proj2 NO N). stop_Q P. now split. }
  advance_Q P x. { now split. }
  destruct UC as [U|U].
  { rewrite (proj2 UNK (conj N U)). stop_Q P. now split. }
  rewrite (proj2 YES (conj N U)).
  advance_Q P x. { now split. }
  (* QS4 *)
  destruct (negb (opt_b (id_eqb (erev x)) (c_sel (env_c e)))) eqn:SEL.
  { stop_Q P. split; [|reflexivity]. apply negb_true_iff in SEL.
    destruct (c_sel (env_c e)) as [rv|]; [|discriminate].
    cbn [opt_b] in SEL. apply (false_ref _ _ (id_eqb_spec _ _ _)) in SEL.
    exists rv. split; congruence. }
  advance_Q P x.
  { split; [|reflexivity]. unfold AQ5. apply negb_false_iff in SEL.
    destruct (c_sel (env_c e)) as [rv|]; [|now left].
    cbn [opt_b] in SEL. apply id_eqb_spec in SEL. right. now subst rv. }
  (* QS5. All three refusal codes take precedence over the page request. *)
  destruct (permission_reason (eval (env_policy e)
    (release_req (env_c e) (erev x) citation None (env_t e)))) as [why|] eqn:RIGHT.
  { stop_Q P. exact (proj1 (permission_fail_ref (QEntry x) _ _ why) RIGHT). }
  advance_Q P x. { exact (proj1 (permission_pass_ref (QEntry x) _ _) RIGHT). }
  (* QS6. The range is local to this request, with an absolute start. *)
  destruct preq as [[f fb]|]; cbn [page_claim requested_fac fallback].
  - destruct (cover (env_m e) (env_policy e) (env_t e) (erev x) f
      (base x + off) len) as [[ps ids]|] eqn:PAGE.
    + apply L10_2_some in PAGE as (C & A & _).
      advance_Q P x.
      { split; [|reflexivity]. right. exists f, fb. split; [reflexivity|left; now split]. }
      now exists (QEntry x).
    + apply L10_2_none in PAGE. destruct fb.
      * advance_Q P x.
        { split; [|reflexivity]. right. exists f, true. auto. }
        now exists (QEntry x).
      * stop_Q P. split; [now exists f|reflexivity].
  - advance_Q P x. { split; [now left|reflexivity]. }
    now exists (QEntry x).
Qed.

(* F-002. A bad range precludes reaching QS5, whatever the policy
   would decide for the citation request. *)
Corollary QS2_priority : forall p e id ev off len preq x,
  K1 (env_m e) -> EntryAt (env_m e) ev x ->
  ~ RevE (env_policy e) ev (env_t e) ->
  (len = 0 \/ off + len > length (txt x)) ->
  admitQ p (env_m e) (env_policy e) (env_c e) (env_t e) id ev off len preq = DW bad_span /\
  forall w, ~ Prefix (QS p e ev off len preq) 6 w.
Proof.
  intros p e id ev off len preq x K A LIVE B.
  assert (P : Prefix (QS p e ev off len preq) 0 Start) by reflexivity.
  advance_Q P x. { now exists x. }
  advance_Q P x. { now split. }
  assert (F : Fail (QS p e ev off len preq) 2 (QEntry x) bad_span) by now split.
  split.
  - apply (admitQ_observation p e id ev off len preq K). stop_Q P. exact F.
  - intro w. apply (fail_stops _ (QS_rows _ _ _ _ _ _ K) _ _ _ P F). lia.
Qed.

(* A failed permission check precludes QS6 even if the requested
   pages conflict and the request disallows fallback. *)
Corollary QS5_priority : forall p e id ev off len preq x why,
  K1 (env_m e) ->
  Prefix (QS p e ev off len preq) 6 (QEntry x) ->
  row_fail (permission_row (QEntry x) (env_policy e)
    (citation_req (env_c e) (erev x) (env_t e))) why ->
  admitQ p (env_m e) (env_policy e) (env_c e) (env_t e) id ev off len preq = DW why /\
  forall w, ~ Prefix (QS p e ev off len preq) 7 w.
Proof.
  intros p e id ev off len preq x why K P F. split.
  - apply (admitQ_observation p e id ev off len preq K). stop_Q P. exact F.
  - intro w. apply (fail_stops _ (QS_rows _ _ _ _ _ _ K) _ _ why P F). lia.
Qed.

(* The same output position serves for every code. G2 supplies K1. *)
Theorem T4r_Q : forall p e u sk h items i id ev off len preq,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (SQ id ev off len preq) ->
  exists x, nth_error items i = Some x /\
    ItemObservation (QS p e ev off len preq) (item_dec x).
Proof.
  intros p [m pi hs os c t] u sk h items i id ev off len preq [D A] OUT POS.
  destruct (L13_4_1 p m pi hs os c t u h items sk i id ev off len preq OUT D POS)
    as (x & AT & DEC).
  exists x. split; [exact AT|]. rewrite DEC.
  apply admitQ_observation. exact (proj1 (proj1 A)).
Qed.

(* SX has one row, independent of its body and of all other decisions. *)
Lemma SX_first_iff : forall why, First SXChain why <-> why = unsupported_type.
Proof.
  intro why.
  assert (F : First SXChain unsupported_type).
  { apply first_at with (k := 0) (w := Start).
    - cbn [row_count SXChain]. lia.
    - reflexivity.
    - reflexivity. }
  split; [intro H; exact (first_unique _ SX_rows _ _ H F)|now intros ->].
Qed.

Theorem T4r_X : forall p e u sk h items i id tag body,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (SX id tag body) ->
  exists x, nth_error items i = Some x /\ ItemObservation SXChain (item_dec x).
Proof.
  intros p e u sk h items i id tag body OK OUT POS.
  destruct (item_outcome p e u sk h items i _ OK OUT POS) as [[x AT] _].
  assert (DEC : item_dec x = DW unsupported_type).
  { apply (N_X p e u items i id tag body). exists sk, h, x.
    split; [exact (proj1 OK)|]. auto. }
  exists x. split; [exact AT|]. intro why. rewrite DEC, SX_first_iff. split; congruence.
Qed.

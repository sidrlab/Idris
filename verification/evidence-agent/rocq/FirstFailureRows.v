(* W13, T4r. Totality and exclusivity at reached rows. Reflection is
   used here to decide the predicates, outside FirstFailureSpec. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec BoundarySpec
  PolicySpec InputSpec AdmissibleA FirstFailureSpec FirstFailurePrefix
  ManifestAlg ManifestRefl LookupRefl PolicyAlg PolicyRefl PageAlg PageRefl
  InputAlg InputRefl PepRefl GateA GateARefl T5View.
Import ListNotations PrefixNotations.

(* G1, TS3 and TS6. *)
Lemma decode_cases : forall (A : Type) (d : option A) (pack : A -> PrefixData) code,
  RowCases (mkRow (fun v => exists x, d = Some x /\ v = pack x)
                  (fun why => d = None /\ why = code)).
Proof.
  intros A [x|] pack code; cbn [row_pass row_fail].
  - left. split.
    + exists (pack x). split; [now exists x|]. intros v (y & E & ->). congruence.
    + intros why [E _]. discriminate.
  - right. split.
    + exists code. split; [auto|]. intros why [_ ->]. reflexivity.
    + intros v (x & E & _). discriminate.
Qed.

Lemma keep_cases : forall w ok bad code,
  ok \/ bad -> (ok -> ~ bad) -> RowCases (keep w ok bad code).
Proof.
  intros w ok bad code [P|F] N; cbn [keep row_pass row_fail].
  - left. split.
    + exists w. split; [auto|]. intros v [_ ->]. reflexivity.
    + intros why [H _]. exact (N P H).
  - right. split.
    + exists code. split; [auto|]. intros why [_ ->]. reflexivity.
    + intros v [H _]. exact (N H F).
Qed.

Lemma require_cases : forall w ok code b,
  (b = true <-> ok) -> RowCases (require_row w ok code).
Proof.
  intros w ok code b H. apply keep_cases; [|tauto].
  rewrite <- H. destruct b; [now left|right; discriminate].
Qed.

Lemma exclude_cases : forall w bad code,
  bad \/ ~ bad -> RowCases (exclude_row w bad code).
Proof. intros. apply keep_cases; tauto. Qed.

(* The shape of the witness follows from the last Pass alone. Discard
   the earlier prefix and all predicates except the final data equality. *)
Local Ltac last_pass H :=
  let v := fresh "prev" in
  destruct H as (_ & v & _ & H);
  destruct v;
  cbn [Pass row_at row_pass FirstFailureSpec.G QS TS no_row
       require_row exclude_row keep permission_row] in H;
  try contradiction;
  repeat lazymatch type of H with
         | exists _, _ => destruct H as [? H]
         | _ /\ _ => destruct H as [_ H]
         end;
  rewrite H.

Lemma G_rows : forall p e u, Determinate (FirstFailureSpec.G p e u).
Proof.
  intros p e u k w B P. cbn [row_count FirstFailureSpec.G] in B.
  destruct k as [|[|[|[|[|[|k]]]]]]; [..|lia].
  - cbn [Prefix] in P. subst w. apply decode_cases.
  - last_pass P. eapply require_cases. apply L3_5.
  - last_pass P. eapply require_cases. apply L5_4.
  - last_pass P. eapply require_cases. apply L5_6.
  - last_pass P. eapply require_cases. apply L6_1.
  - last_pass P. eapply require_cases. apply L7_1.
Qed.

(* QS5, TS8a and TS8b. The four EvalResult alternatives are exhaustive
   even with several matching rules. *)
Lemma permission_cases : forall w pi rq, RowCases (permission_row w pi rq).
Proof.
  intros w pi rq. cbn [permission_row row_pass row_fail].
  unfold unique. setoid_rewrite <- eval_result_ref.
  destruct (eval pi rq) as [|[|]|].
  - left. split.
    + exists w. split; [auto|]. intros v [_ ->]. reflexivity.
    + intros why [[H _]|[[H _]|[H _]]]; discriminate.
  - right. split.
    + exists permission_revoked. split; [auto|].
      intros why [[_ ->]|[[H _]|[H _]]]; congruence.
    + intros v [H _]. discriminate.
  - right. split.
    + exists permission_denied. split; [auto|].
      intros why [[H _]|[[_ ->]|[H _]]]; congruence.
    + intros v [H _]. discriminate.
  - right. split.
    + exists permission_unknown. split; [auto|].
      intros why [[H _]|[[H _]|[_ ->]]]; congruence.
    + intros v [H _]. discriminate.
Qed.

(* QS1a and TS7. K1 supplies the missing uniqueness clause of L10_3. *)
Lemma lookup_entry : forall m ev x, K1 m ->
  lookup ev m = Some x <-> EntryAt m ev x.
Proof.
  intros m ev x K. rewrite (L10_3 m ev x K). unfold EntryAt.
  split; [tauto|]. intros [I E]. split; [exact I|]. split; [exact E|].
  intros y J D. exact (nodup_map_unique _ _ eid _ y x (proj1 K) J I (eq_trans D (eq_sym E))).
Qed.

Lemma entry_cases : forall m ev, K1 m ->
  RowCases (mkRow (fun v => exists x, EntryAt m ev x /\ v = QEntry x)
                  (fun why => ~ (exists x, EntryAt m ev x) /\ why = missing_entry)).
Proof.
  intros m ev K. cbn [row_pass row_fail].
  unfold unique. setoid_rewrite <- (fun x => lookup_entry m ev x K).
  destruct (lookup ev m) as [x|].
  - left. split.
    + exists (QEntry x). split; [now exists x|]. intros v (y & E & ->). congruence.
    + intros why [N _]. apply N. now exists x.
  - right. split.
    + exists missing_entry. split; [|intros why [_ ->]; reflexivity].
      split; [intros [x E]; discriminate|reflexivity].
    + intros v (x & E & _). discriminate.
Qed.

(* QS3. A two-point set, including the case where both offsets agree. *)
Lemma endpoint_cases : forall p x off len,
  (NoEndpoint p x off len \/ ~ NoEndpoint p x off len) /\
  (UnknownEndpoint p x off len \/ ~ UnknownEndpoint p x off len).
Proof.
  intros p x off len. unfold NoEndpoint, UnknownEndpoint.
  assert (D : forall A : Prop, {A} + {~ A} -> A \/ ~ A) by (intros A [H|H]; auto).
  split; rewrite <- Exists_exists; apply D;
    apply Exists_dec; intro a.
  - destruct (boundary_oracle _ _ _) as [[]|]; [right|left|right]; congruence.
  - destruct (boundary_oracle _ _ _) as [b|].
    + right. intros [E _]. discriminate.
    + destruct (in_dec Nat.eq_dec (base x + a) (att x)); [right|left]; tauto.
Qed.

Lemma page_cases : forall e x off len preq w,
  RowCases (keep w
    (preq = None \/ exists f fb, preq = Some (mkPageRequest f fb) /\
      (PageRange e x off len f \/ fb = true))
    (exists f, preq = Some (mkPageRequest f false) /\ ~ PageRange e x off len f)
    unverified_page).
Proof.
  intros e x off len preq w. apply keep_cases.
  - destruct preq as [[f fb]|]; [|now left; left].
    destruct (cover (env_m e) (env_policy e) (env_t e) (erev x) f
      (base x + off) len) as [[ps ids]|] eqn:C.
    + apply L10_2_some in C as (A & B & _).
      left. right. exists f, fb. split; [reflexivity|left; now split].
    + apply L10_2_none in C. destruct fb.
      * left. right. exists f, true. auto.
      * right. now exists f.
  - intros [E|(f & fb & E & H)] (g & D & N); [congruence|].
    rewrite E in D. injection D as <- ->. destruct H; [contradiction|discriminate].
Qed.

Lemma QS_rows : forall p e ev off len preq,
  K1 (env_m e) -> Determinate (QS p e ev off len preq).
Proof.
  intros p e ev off len preq K k w B P. cbn [row_count QS] in B.
  destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; [..|lia].
  - cbn [Prefix] in P. subst w. now apply entry_cases.
  - last_pass P. apply exclude_cases. rewrite <- revEb_ref.
    destruct (revEb _ _ _); [now left|right; discriminate].
  - last_pass P. apply keep_cases; unfold AQ2; lia.
  - last_pass P. apply exclude_cases. apply endpoint_cases.
  - last_pass P. apply exclude_cases. apply endpoint_cases.
  - last_pass P. cbn [row_at QS]. apply keep_cases.
    + unfold AQ5. destruct (c_sel (env_c e)) as [rv|]; [|now left; left].
      destruct (id_eq_dec rv (erev x)) as [->|D]; [now left; right|right; now exists rv].
    + intros [E|E] (rv & H & N); congruence.
  - last_pass P. apply permission_cases.
  - last_pass P. apply page_cases.
Qed.

(* TS1. A bounded search in the observed prefix of I. No information
   about the decision at i or the planned quotation rows is needed. *)
Lemma basis_cases : forall items i qr,
  (exists j q, AT1 items i j qr q) \/ ~ (exists j q, AT1 items i j qr q).
Proof.
  intros items i qr. unfold AT1. induction i as [|i IH].
  - right. intros (j & q & L & _). lia.
  - destruct IH as [(j & q & L & E)|N].
    + left. exists j, q. split; [lia|exact E].
    + assert (D : (exists q, nth_error items i = Some (mkItem qr KQ (DQ q))) \/
                  ~ (exists q, nth_error items i = Some (mkItem qr KQ (DQ q)))).
      { destruct (nth_error items i) as [[id [] d]|]; try (right; intros [q E]; discriminate).
        destruct d as [q| |]; try (right; intros [x E]; discriminate).
        destruct (id_eq_dec id qr) as [->|NE].
        - left. now exists q.
        - right. intros [x E]. congruence. }
      destruct D as [[q E]|D].
      * left. exists i, q. split; [lia|exact E].
      * right. intros (j & q & L & E). destruct (Nat.eq_dec i j) as [->|NE].
        -- apply D. now exists q.
        -- apply N. exists j, q. split; [lia|exact E].
Qed.

Lemma basis_unique : forall items i qr j q j' q',
  NoDup (map item_pid items) ->
  AT1 items i j qr q -> AT1 items i j' qr q' -> j = j' /\ q = q'.
Proof.
  intros items i qr j q j' q' ND [_ E] [_ D].
  pose proof (unique_position _ _ item_pid items _ _ _ _ ND E D eq_refl) as EQ.
  subst j'. split; congruence.
Qed.

Lemma basis_row : forall items i qr,
  NoDup (map item_pid items) ->
  RowCases (mkRow (fun v => exists j q, AT1 items i j qr q /\ v = TBasis j q)
                  (fun why => ~ (exists j q, AT1 items i j qr q) /\ why = missing_basis)).
Proof.
  intros items i qr ND. cbn [row_pass row_fail].
  destruct (basis_cases items i qr) as [(j & q & H)|N].
  - left. split.
    + exists (TBasis j q). split; [now exists j, q|].
      intros v (j' & q' & D & ->).
      destruct (basis_unique items i qr j q j' q' ND H D) as [-> ->]. reflexivity.
    + intros why [N _]. apply N. now exists j, q.
  - right. split.
    + exists missing_basis. split; [auto|]. intros why [_ ->]. reflexivity.
    + intros v (j & q & H & _). apply N. now exists j, q.
Qed.

(* TS2 and TS4. Only a count of one can supply data to the next row. *)
Lemma count_cases : forall n (P : PrefixData -> Prop) missing ambiguous,
  (forall v, P v -> n = 1) -> (n = 1 -> exists! v, P v) ->
  RowCases (mkRow P (CountFailure n missing ambiguous)).
Proof.
  intros n P missing ambiguous N U. cbn [row_pass row_fail]. unfold CountFailure.
  destruct n as [|[|n]].
  - right. split.
    + exists missing. split; [auto|]. intros why [[_ ->]|[H _]]; [reflexivity|lia].
    + intros v H. discriminate (N v H).
  - left. split; [now apply U|]. intros why [[H _]|[H _]]; lia.
  - right. split.
    + exists ambiguous. split; [right; split; [lia|reflexivity]|].
      intros why [[H _]|[_ ->]]; [discriminate|reflexivity].
    + intros v H. discriminate (N v H).
Qed.

Lemma one_row : forall {A tag} (key : A -> Id tag) id xs,
  key_count key id xs = 1 -> exists a, select_key key id xs = [a].
Proof.
  intros A tag key id xs. rewrite <- select_key_count.
  destruct (select_key key id xs) as [|a [|b l]]; [discriminate| |discriminate].
  intro. now exists a.
Qed.

Lemma payload_cases : forall (payload : Payload) id j q,
  RowCases (mkRow (fun v => key_count fst id payload = 1 /\
                       exists b, In (id,b) payload /\ v = TBytes j q b)
                  (CountFailure (key_count fst id payload) missing_payload ambiguous_payload)).
Proof.
  intros payload id j q. apply count_cases; [intros v [N _]; exact N|].
  intro N. destruct (one_row fst id payload N) as [[key b] E].
  change (payload_rows id payload = [(key,b)]) in E.
  pose proof (proj1 (L10_4_payload _ _ _) E) as (_ & I & K).
  cbn [fst] in K. subst key.
  exists (TBytes j q b). split; [split; [exact N|now exists b]|].
  intros v (_ & b' & J & ->).
  assert (D : payload_rows id payload = [(id,b')]) by (apply L10_4_payload; auto).
  congruence.
Qed.

Lemma record_cases : forall e j q b tp,
  RowCases (mkRow (fun v => exists r, AT3 e tp r /\ v = TRecord j q b tp r)
                  (CountFailure (key_count rec_id (tp_proc tp) (env_o e))
                     missing_record ambiguous_record)).
Proof.
  intros e j q b tp. apply count_cases; [intros v (r & H & _); exact (proj1 H)|].
  intro N. destruct (one_row rec_id _ _ N) as [r E].
  change (record_rows (tp_proc tp) (env_o e) = [r]) in E.
  exists (TRecord j q b tp r). split.
  - exists r. split; [now apply L10_4_record|reflexivity].
  - intros v (s & H & ->). apply L10_4_record in H. congruence.
Qed.

(* TS7. If the entry is absent both sides are false. *)
Lemma segments_ok_ref : forall p m q gs, K1 m ->
  segmentsb p m q gs = true <-> SegOK p m q gs.
Proof.
  intros p m q gs K. rewrite segments_ref. split.
  - intros (x & E & A & B). split; [exact A|]. exists x.
    split; [now apply lookup_entry|exact B].
  - intros (A & x & E & B). exists x. split; [now apply lookup_entry|auto].
Qed.

Lemma TS_rows : forall p e payload items i id qr,
  K1 (env_m e) -> NoDup (map item_pid items) ->
  Determinate (TS p e payload items i id qr).
Proof.
  intros p e payload items i id qr K ND k w B P. cbn [row_count TS] in B.
  destruct k as [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]; [..|lia].
  - cbn [Prefix] in P. subst w. now apply basis_row.
  - last_pass P. apply payload_cases.
  - last_pass P. apply decode_cases.
  - last_pass P. apply record_cases.
  - last_pass P. eapply require_cases. apply L8_1_match.
  - last_pass P. eapply require_cases. apply L8_1_pol.
  - last_pass P. apply decode_cases.
  - last_pass P. eapply require_cases. now apply segments_ok_ref.
  - last_pass P. apply permission_cases.
  - last_pass P. apply permission_cases.
Qed.

Lemma SX_rows : Determinate SXChain.
Proof.
  intros [|k] w B P; [|cbn [row_count SXChain] in B; lia].
  cbn [Prefix] in P. subst w. right. split.
  - exists unsupported_type. split; [reflexivity|]. intros why E. symmetry. exact E.
  - intros v H. exact H.
Qed.

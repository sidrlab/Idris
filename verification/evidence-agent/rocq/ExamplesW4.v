(* Synthetic W4 examples for T1′ (A1-r5 §13.1). Positive cases apply T1′ to
   concrete gate_a runs; negative and conflict cases quantify over every unit u.
   The last section refutes each mutated statement of reviews/w4/reproduce.sh,
   so a rejected mutant is a false statement, not only a broken script
   (W3-I-04). These are examples, not the W7 non-vacuity theorems. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg ManifestSpec
  ManifestRefl BoundarySpec PolicySpec PolicyAlg PolicyRefl GenericSpec PageSpec
  PageAlg PageRefl InputSpec AdmissibleA GateA GateASound ExamplesA ExamplesW3
  T1Admissible TheoremsA.
Import ListNotations.

Definition header0 := mkHeader (mkId 7) (mkId 5) (mkId 2) ctx 10.
Definition one_item q := UnitOk header0 [mkItem qid KQ (DQ q)].
Definition one_sq ev off len preq :=
  params all_boundaries (mkSk (mkId 7) [SQ qid ev off len preq]) provider_parse.
Definition no_payload := mkRawUnit [] [].

Lemma wf_manifest : WF_K one_schema all_boundaries manifest.
Proof. apply L3_5. vm_compute. reflexivity. Qed.

Lemma in_snapshot : forall aa e, In e (entries (snapshot aa)) -> e = entry.
Proof. intros aa e [<-|[]]. reflexivity. Qed.

Lemma slice_In : forall (A : Type) (x : A) l off len, In x (slice l off len) -> In x l.
Proof.
  intros A x l off len H. unfold slice in H.
  rewrite <- (firstn_skipn off l). apply in_or_app. right.
  rewrite <- (firstn_skipn len (skipn off l)). apply in_or_app. left. exact H.
Qed.

(* Positive: the W2 assembled run, Verified on two pages. *)
Definition positive_items :=
  [mkItem qid KQ ok_quote; mkItem tid (KT qid) (DT (trans0 test_provider 14));
   mkItem xid (KX 99) (DW unsupported_type)].

Lemma positive_run :
  gate_a p0 (env manifest current [old_policy] [record0]) (mkRawUnit [] body) =
  UnitOk header0 positive_items.
Proof. exact assembled_exact_output. Qed.

Example positive_verified_page_facts :
  q_txt (quote0 verified0 28) = slice source 0 4 /\ 10 < q_vu (quote0 verified0 28) /\
  Covered manifest current 10 test_rev test_fac 3 4 /\
  PgCoh manifest current 10 test_rev test_fac 3 4 /\
  PagesRel manifest current 10 test_rev test_fac 3 4 [mkId 12; mkId 14] /\
  CanonSet (fun x y : AnchorId => id_nat x < id_nat y) [mkId 1; mkId 2]
    (UsedSet manifest current 10 test_rev test_fac 3 4).
Proof.
  destruct (T1' _ _ _ _ _ 0 qid KQ (quote0 verified0 28) positive_run eq_refl)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & _ & _ & C & D & _ & F & G).
  apply in_snapshot in I. subst e.
  destruct D as ((_ & O & L) & _). cbn in O, L. subst off len.
  destruct C as (C & _). destruct F as (_ & F).
  destruct G as (_ & G & _).
  destruct (G test_fac _ _ eq_refl) as (_ & Cov & Coh & Rel & Can).
  exact (conj C (conj F (conj Cov (conj Coh (conj Rel Can))))).
Qed.

(* Positive: E-05 analogue, a fragment with base 3 quoted from offset 1. *)
Definition fragment_quote :=
  mkQuote qid [1614; 1578] (eid entry) 1 2 test_rev (eobj entry) (orig entry) 4
    (mkId 5) (mkId 2) NoClaim 28.

Example fragment_run :
  gate_a (one_sq (eid entry) 1 2 None) (env manifest current [] []) no_payload =
  one_item fragment_quote.
Proof. vm_compute. reflexivity. Qed.

Example fragment_absolute_coordinate :
  q_aoff fragment_quote = base entry + 1 /\ q_txt fragment_quote = slice (txt entry) 1 2.
Proof.
  destruct (T1' _ _ _ _ _ 0 qid KQ fragment_quote fragment_run eq_refl)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & _ & _ & C & D & _).
  apply in_snapshot in I. subst e.
  destruct D as ((_ & O & L) & _ & A & _). cbn in O, L. subst off len.
  exact (conj A (proj1 C)).
Qed.

(* Positive TextOnly under a page conflict with fallback. *)
Definition textonly_quote := quote0 (TextOnly test_fac) 28.

Example textonly_conflict_run :
  gate_a (one_sq (eid entry) 0 4 (Some (mkPageRequest test_fac true)))
    (env conflict_manifest current [] []) no_payload = one_item textonly_quote.
Proof. vm_compute. reflexivity. Qed.

Example textonly_conflict_facts :
  ~ (Covered conflict_manifest current 10 test_rev test_fac 3 4 /\
     PgCoh conflict_manifest current 10 test_rev test_fac 3 4).
Proof.
  destruct (T1' _ _ _ _ _ 0 qid KQ textonly_quote textonly_conflict_run eq_refl)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & _ & _ & _ & D & _ & _ & G).
  apply in_snapshot in I. subst e.
  destruct D as ((_ & _ & L) & _). cbn in L. subst len.
  destruct G as (_ & _ & G).
  destruct (G test_fac eq_refl) as (_ & N). exact N.
Qed.

Example textonly_without_fallback_withheld :
  gate_a (one_sq (eid entry) 0 4 (Some (mkPageRequest test_fac false)))
    (env conflict_manifest current [] []) no_payload =
  UnitOk header0 [mkItem qid KQ (DW unverified_page)].
Proof. vm_compute. reflexivity. Qed.

(* Negative: text outside the only entry is never released, for any unit. *)
Example text_outside_source_never_released : forall p hs os u h items i id k q,
  gate_a p (env manifest current hs os) u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) ->
  q_txt q <> [97; 98; 99; 100].
Proof.
  intros p hs os u h items i id k q G N E.
  destruct (T1' _ _ _ _ _ _ _ _ _ G N)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & _ & _ & C & _).
  apply in_snapshot in I. subst e. destruct C as (C & _).
  assert (X : In 97 (q_txt q)) by (rewrite E; left; reflexivity).
  rewrite C in X. apply slice_In in X. cbn in X.
  repeat destruct X as [X|X]; try discriminate X; contradiction.
Qed.

(* Negative: a revoked entry yields no quote in any unit. *)
Definition revoking := mkPolicy (mkId 2) 8 30 [cite; trans; display] [] []
  [(eid entry, 10)] [] [].

Example revoked_entry_never_quoted : forall p hs os u h items i id k q,
  gate_a p (mkEnv manifest revoking hs os ctx 10) u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) -> False.
Proof.
  intros p hs os u h items i id k q G N.
  destruct (T1' _ _ _ _ _ _ _ _ _ G N)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & A & _).
  apply in_snapshot in I. subst e. destruct A as (E & _ & R).
  apply R. rewrite <- E. exists 10. split; [left; reflexivity|cbn; lia].
Qed.

(* Negative, M1.1 / B-01: a letter with harakat is never split. *)
Definition cluster_entry :=
  mkEntry (mkId 2) test_rev (Some 2) (mkId 7) 0 [1576; 1614] [] [] [] (mkId 9).
Definition cluster_manifest := mkManifest 1 [cluster_entry] [].
Definition cluster_gbw : gbw_type :=
  fun _ _ _ i => if i =? 1 then Some false else Some true.
Definition cluster_sq off len :=
  params cluster_gbw (mkSk (mkId 7) [SQ qid (mkId 2) off len None]) provider_parse.

Lemma cluster_no_inner : ~ BoundaryOK cluster_gbw cluster_entry 1.
Proof. intros [H|[H _]]; discriminate H. Qed.

Example cluster_runs :
  gate_a (cluster_sq 0 2) (env cluster_manifest current [] []) no_payload =
    one_item (mkQuote qid [1576; 1614] (mkId 2) 0 2 test_rev (mkId 7) (mkId 9) 0
      (mkId 5) (mkId 2) NoClaim 28) /\
  gate_a (cluster_sq 0 1) (env cluster_manifest current [] []) no_payload =
    UnitOk header0 [mkItem qid KQ (DW bad_span)].
Proof. split; vm_compute; reflexivity. Qed.

Example cluster_never_split : forall p hs os u h items i id k q,
  gp_gbw p = cluster_gbw ->
  gate_a p (env cluster_manifest current hs os) u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) ->
  q_txt q = [1576; 1614].
Proof.
  intros p hs os u h items i id k q GB G N.
  destruct (T1' _ _ _ _ _ _ _ _ _ G N)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & _ & B & C & _ & E & _).
  destruct I as [<-|[]].
  destruct B as ((L1 & L2) & _). destruct C as (C & _).
  destruct E as ((BL & BR) & _). rewrite GB in BL, BR.
  cbn in L2. rewrite C.
  destruct off as [|[|off]]; [|exfalso; exact (cluster_no_inner BL)|cbn in L2; lia].
  destruct len as [|[|[|len]]]; try lia.
  - exfalso. exact (cluster_no_inner BR).
  - reflexivity.
Qed.

(* Conflict: a page conflict on the range excludes Verified, for any unit. *)
Example page_conflict_excludes_verified : forall p hs os u h items i id k q ps ids,
  gate_a p (env conflict_manifest current hs os) u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) ->
  q_aoff q = 3 -> q_len q = 4 -> q_page q <> Verified test_fac ps ids.
Proof.
  intros p hs os u h items i id k q ps ids G N A L V.
  destruct (T1' _ _ _ _ _ _ _ _ _ G N)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & _ & _ & _ & D & _ & _ & Gp).
  apply in_snapshot in I. subst e.
  destruct D as ((_ & _ & Q) & _). rewrite L in Q. subst len.
  destruct Gp as (_ & Gp & _).
  destruct (Gp test_fac ps ids V) as (_ & _ & Coh & _).
  rewrite A in Coh. exact (conflict_not_coherent Coh).
Qed.

(* Conflict, A1-F01 / M1.5: one locator, two manifests, different text.
   Inside one manifest the pair violates K4 and the unit is withheld. *)
Definition frag_left := mkEntry (mkId 21) test_rev None (mkId 7) 0 [97; 98] [] [] [] (mkId 9).
Definition frag_right := mkEntry (mkId 22) test_rev None (mkId 7) 1 [99] [] [] [] (mkId 9).
Definition left_only := mkManifest 1 [frag_left] [].
Definition right_only := mkManifest 1 [frag_right] [].
Definition frag_quote x ev off :=
  mkQuote qid x ev off 1 test_rev (mkId 7) (mkId 9) 1 (mkId 5) (mkId 2) NoClaim 28.

Example cross_manifest_runs :
  gate_a (one_sq (mkId 21) 1 1 None) (env left_only current [] []) no_payload =
    one_item (frag_quote [98] (mkId 21) 1) /\
  gate_a (one_sq (mkId 22) 0 1 None) (env right_only current [] []) no_payload =
    one_item (frag_quote [99] (mkId 22) 0) /\
  gate_a (one_sq (mkId 21) 1 1 None)
    (env (mkManifest 1 [frag_left; frag_right] []) current [] []) no_payload =
    UnitW invalid_snapshot.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

Example cross_manifest_union_violates_K4 : forall mu,
  entries mu = entries left_only ++ entries right_only -> ~ K4 mu.
Proof.
  intros mu E K.
  assert (Il : In frag_left (entries mu)) by (rewrite E; left; reflexivity).
  assert (Ir : In frag_right (entries mu)) by (rewrite E; right; left; reflexivity).
  destruct (K frag_left frag_right Il Ir eq_refl) as (_ & _ & AT).
  assert (X := AT 1 98 99 eq_refl eq_refl). discriminate X.
Qed.

(* (h) at work: one M, two units, one locator, one text. *)
Example same_manifest_same_text : forall u1 u2 h1 h2 items1 items2 i1 i2 id1 id2
    k1 k2 q1 q2 p1 p2 pi1 pi2 hs1 hs2 os1 os2 c1 c2 t1 t2,
  gate_a p1 (mkEnv left_only pi1 hs1 os1 c1 t1) u1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
  gate_a p2 (mkEnv left_only pi2 hs2 os2 c2 t2) u2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  q_txt q1 = q_txt q2.
Proof.
  intros u1 u2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2 q1 q2 p1 p2 pi1 pi2 hs1 hs2
    os1 os2 c1 c2 t1 t2 G1 N1 G2 N2 ER EA EL.
  exact (proj1 (T1'_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1 N1 G2 N2 eq_refl ER EA EL)).
Qed.

(* Refutations of the mutated statements in reviews/w4/reproduce.sh. Each
   definition below copies one mutant of AdmissibleA.v; each example shows that
   the clause lemma of T1Admissible.v becomes false under that mutant. *)

Definition AQ1_no_revocation (m : Manifest) (pi : Policy) (t : Time) (ev : EvId)
    (e : Entry) : Prop :=
  In e (entries m) /\ eid e = ev /\
  (forall e', In e' (entries m) -> eid e' = ev -> e' = e) /\ True.

Example mutant_revocation_refuted :
  ~ (forall m pi t ev e, AQ1_no_revocation m pi t ev e ->
       In e (entries m) /\ T1_a m pi t ev e).
Proof.
  intro H.
  assert (P : AQ1_no_revocation manifest revoking 10 (eid entry) entry).
  { split; [left; reflexivity|]. split; [reflexivity|]. split; [|exact I].
    intros e' I' _. exact (in_snapshot _ _ I'). }
  destruct (H _ _ _ _ _ P) as (_ & _ & _ & R).
  apply R. exists 10. split; [left; reflexivity|lia].
Qed.

Definition AQ2_maybe_empty (e : Entry) (off len : nat) : Prop :=
  True /\ off + len <= length (txt e).
Definition empty_quote :=
  mkQuote qid [] (eid entry) 0 0 test_rev (eobj entry) (orig entry) 3
    (mkId 5) (mkId 2) NoClaim 28.

Example mutant_empty_span_refuted :
  ~ (forall s g p m pi id ev e off len q,
       WF_K s g m -> In e (entries m) -> AQ2_maybe_empty e off len ->
       AQ7 p m pi id ev off len e q -> T1_b e off len q).
Proof.
  intro H.
  assert (A7 : AQ7 p0 manifest current qid (eid entry) 0 0 entry empty_quote)
    by (repeat split).
  assert (A2 : AQ2_maybe_empty entry 0 0) by (split; [exact I|cbn; lia]).
  destruct (H _ _ _ _ _ _ _ _ _ _ _ wf_manifest (or_introl eq_refl) A2 A7)
    as ((L & _) & _).
  lia.
Qed.

Definition AQ7_relative_aoff (p : GateParams) (m : Manifest) (pi : Policy)
    (id : PropId) (ev : EvId) (off len : nat) (e : Entry) (q : QuoteOut) : Prop :=
  q_pid q = id /\ q_ev q = ev /\ q_off q = off /\ q_len q = len /\
  q_rev q = erev e /\ q_obj q = eobj e /\ q_orig q = orig e /\
  q_aoff q = off /\ q_kid q = gp_kid p m /\ q_ppid q = policy_id pi.
Definition relative_quote :=
  mkQuote qid source (eid entry) 0 4 test_rev (eobj entry) (orig entry) 0
    (mkId 5) (mkId 2) NoClaim 28.

Example mutant_relative_aoff_refuted :
  ~ (forall s g p m pi id ev e off len q,
       WF_K s g m -> In e (entries m) -> AQ2 e off len ->
       AQ7_relative_aoff p m pi id ev off len e q -> T1_b e off len q).
Proof.
  intro H.
  assert (A7 : AQ7_relative_aoff p0 manifest current qid (eid entry) 0 4 entry
    relative_quote) by (repeat split).
  assert (A2 : AQ2 entry 0 4) by (split; cbn; lia).
  destruct (H _ _ _ _ _ _ _ _ _ _ _ wf_manifest (or_introl eq_refl) A2 A7)
    as (_ & (B & _) & _).
  cbn in B. lia.
Qed.

Definition AQ3_same_length (e : Entry) (off len : nat) (q : QuoteOut) : Prop :=
  exists y z, length (txt e) = length (y ++ q_txt q ++ z) /\ length y = off /\
    length (q_txt q) = len.
Definition same_length_quote :=
  mkQuote qid [97; 98; 99; 100] (eid entry) 0 4 test_rev (eobj entry) (orig entry) 3
    (mkId 5) (mkId 2) NoClaim 28.

Example mutant_same_length_text_refuted :
  ~ (forall m e off len q, K2 m -> In e (entries m) -> AQ3_same_length e off len q ->
       T1_c e off len q).
Proof.
  intro H.
  assert (A3 : AQ3_same_length entry 0 4 same_length_quote)
    by (exists [], []; repeat split).
  destruct (H _ _ _ _ _ (proj1 (proj2 wf_manifest)) (or_introl eq_refl) A3) as (E & _).
  vm_compute in E. discriminate E.
Qed.

Definition AQ7_no_kid (p : GateParams) (m : Manifest) (pi : Policy)
    (id : PropId) (ev : EvId) (off len : nat) (e : Entry) (q : QuoteOut) : Prop :=
  q_pid q = id /\ q_ev q = ev /\ q_off q = off /\ q_len q = len /\
  q_rev q = erev e /\ q_obj q = eobj e /\ q_orig q = orig e /\
  q_aoff q = base e + off /\ True /\ q_ppid q = policy_id pi.
Definition foreign_kid_quote :=
  mkQuote qid source (eid entry) 0 4 test_rev (eobj entry) (orig entry) 3
    (mkId 6) (mkId 2) NoClaim 28.

Example mutant_manifest_digest_refuted :
  ~ (forall p m pi c t sk h id ev off len e q,
       AQ7_no_kid p m pi id ev off len e q ->
       h = mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t ->
       T1_d p m pi c t sk h ev off len e q).
Proof.
  intro H.
  assert (A7 : AQ7_no_kid p0 manifest current qid (eid entry) 0 4 entry
    foreign_kid_quote) by (repeat split).
  destruct (H _ _ _ ctx 10 skeleton header0 _ _ _ _ _ _ A7 eq_refl)
    as (_ & _ & _ & (K & _) & _).
  discriminate K.
Qed.

Definition AQ4_right_only (p : GateParams) (e : Entry) (off len : nat) : Prop :=
  True /\ BoundaryOK (gp_gbw p) e (off + len).
Definition split_quote :=
  mkQuote qid [1614] (mkId 2) 1 1 test_rev (mkId 7) (mkId 9) 1
    (mkId 5) (mkId 2) NoClaim 28.

Example mutant_left_boundary_refuted :
  ~ (forall p m pi id ev e off len q,
       WF_K (gp_scheme p) (gp_gbw p) m -> In e (entries m) -> AQ2 e off len ->
       AQ4_right_only p e off len -> AQ7 p m pi id ev off len e q ->
       T1_e p m off len e q).
Proof.
  intro H.
  assert (W : WF_K one_schema cluster_gbw cluster_manifest)
    by (apply L3_5; vm_compute; reflexivity).
  assert (A2 : AQ2 cluster_entry 1 1) by (split; cbn; lia).
  assert (A4 : AQ4_right_only (cluster_sq 1 1) cluster_entry 1 1)
    by (split; [exact I|left; reflexivity]).
  assert (A7 : AQ7 (cluster_sq 1 1) cluster_manifest current qid (mkId 2) 1 1
    cluster_entry split_quote) by (repeat split).
  destruct (H (cluster_sq 1 1) _ _ _ _ _ _ _ _ W (or_introl eq_refl) A2 A4 A7)
    as ((BL & _) & _).
  exact (cluster_no_inner BL).
Qed.

Definition AQ6_dropped (pi : Policy) (c : RequestContext) (t : Time) (e : Entry) : Prop :=
  True.
Definition no_rules := new_policy [].
Definition unpermitted_quote := quote0 NoClaim 38.

Lemma lease_without_anchors : forall pi rq ev v m t rv s n,
  v = leaseQ pi rq ev [] ->
  LeaseQOK pi rq ev (QuoteAnchorSet m pi t None rv s n) v.
Proof.
  intros pi rq ev v m t rv s n E.
  apply (proj2 (L5_7 pi rq ev [] _ v (fun x => iff_refl False))). exact E.
Qed.

Example mutant_permission_refuted :
  ~ (forall p m pi c t ev preq e len q,
       WF_K (gp_scheme p) (gp_gbw p) m -> Fresh pi t ->
       AQ6_dropped pi c t e -> AQ9 m pi c t ev preq e len q -> T1_f p m pi c t e q).
Proof.
  intro H.
  assert (A9 : AQ9 manifest no_rules ctx 10 (eid entry) None entry 4 unpermitted_quote).
  { apply lease_without_anchors. vm_compute. reflexivity. }
  assert (F : Fresh no_rules 10) by (split; cbn; lia).
  destruct (H p0 _ _ _ _ _ _ _ _ _ wf_manifest F I A9) as ((_ & _ & P) & _).
  destruct P as (_ & (r & R & _) & _). exact R.
Qed.

Definition AQ9_from_zero (m : Manifest) (pi : Policy) (c : RequestContext) (t : Time)
    (ev : EvId) (preq : option PageRequest) (e : Entry) (len : nat) (q : QuoteOut) : Prop :=
  LeaseQOK pi (citation_req c (erev e) 0) ev
    (QuoteAnchorSet m pi t preq (erev e) (q_aoff q) len) (q_vu q).
Definition short_cite := assume_allow 7 citation Any 5.
Definition two_cites := new_policy [cite; short_cite].
Definition early_lease_quote := quote0 NoClaim 5.

Example mutant_lease_from_zero_refuted :
  ~ (forall p m pi c t ev preq e len q,
       WF_K (gp_scheme p) (gp_gbw p) m -> Fresh pi t ->
       AQ6 pi c t e -> AQ9_from_zero m pi c t ev preq e len q -> T1_f p m pi c t e q).
Proof.
  intro H.
  assert (A6 : AQ6 two_cites ctx 10 entry).
  { apply permission_none. vm_compute. reflexivity. }
  assert (A9 : AQ9_from_zero manifest two_cites ctx 10 (eid entry) None entry 4
    early_lease_quote).
  { apply lease_without_anchors. vm_compute. reflexivity. }
  assert (F : Fresh two_cites 10) by (split; cbn; lia).
  destruct (H p0 _ _ _ _ _ _ _ _ _ wf_manifest F A6 A9) as (_ & L).
  cbn in L. lia.
Qed.

Definition PageOK_no_fallback (m : Manifest) (pi : Policy) (t : Time)
    (preq : option PageRequest) (rv : RevId) (s n : nat) (pg : PageSt) : Prop :=
  match preq with
  | None => pg = NoClaim
  | Some pr =>
    let f := requested_fac pr in
    let C := Covered m pi t rv f s n /\ PgCoh m pi t rv f s n in
    (exists ps ids, pg = Verified f ps ids /\ C /\
       PagesRel m pi t rv f s n ps /\
       CanonSet AnchorLt ids (UsedSet m pi t rv f s n)) \/
    (pg = TextOnly f /\ ~ C)
  end.

Example mutant_textonly_without_fallback_refuted :
  ~ (forall m pi t preq e len q,
       PageOK_no_fallback m pi t preq (erev e) (q_aoff q) len (q_page q) ->
       T1_g m pi t preq e len q).
Proof.
  intro H.
  assert (P : PageOK_no_fallback conflict_manifest current 10
    (Some (mkPageRequest test_fac false)) (erev entry) (q_aoff textonly_quote) 4
    (q_page textonly_quote)).
  { right. split; [reflexivity|]. intros [_ C]. exact (conflict_not_coherent C). }
  destruct (H _ _ _ _ _ _ _ P) as (_ & _ & G).
  destruct (G test_fac eq_refl) as (E & _). discriminate E.
Qed.

Definition PageOK_no_coherence (m : Manifest) (pi : Policy) (t : Time)
    (preq : option PageRequest) (rv : RevId) (s n : nat) (pg : PageSt) : Prop :=
  match preq with
  | None => pg = NoClaim
  | Some pr =>
    let f := requested_fac pr in
    let C := Covered m pi t rv f s n /\ PgCoh m pi t rv f s n in
    (exists ps ids, pg = Verified f ps ids /\ Covered m pi t rv f s n /\
       PagesRel m pi t rv f s n ps /\
       CanonSet AnchorLt ids (UsedSet m pi t rv f s n)) \/
    (pg = TextOnly f /\ fallback pr = true /\ ~ C)
  end.

Lemma PageAt_more_anchors : forall m m' pi t rv f p g,
  (forall a, In a (anchors m) -> In a (anchors m')) ->
  PageAt m pi t rv f p g -> PageAt m' pi t rv f p g.
Proof.
  intros m m' pi t rv f p g S (a & (I & V & R & Rv & F) & Sp & Pg).
  exists a. exact (conj (conj (S a I) (conj V (conj R (conj Rv F)))) (conj Sp Pg)).
Qed.

Lemma conflict_has_manifest_anchors : forall a,
  In a (anchors manifest) -> In a (anchors conflict_manifest).
Proof. intros a [E|[E|[]]]; subst a; cbn; auto. Qed.

Lemma conflict_covered_pages :
  Covered conflict_manifest current 10 test_rev test_fac 3 4 /\
  PagesRel conflict_manifest current 10 test_rev test_fac 3 4 [mkId 12; mkId 14] /\
  CanonSet AnchorLt [mkId 1; mkId 2; mkId 3]
    (UsedSet conflict_manifest current 10 test_rev test_fac 3 4).
Proof.
  destruct positive_verified_page_facts as (_ & _ & Cov & _ & (gs & L & G & E) & _).
  split; [|split].
  - intros x X. destruct (Cov x X) as [g P].
    exists g. exact (PageAt_more_anchors _ _ _ _ _ _ _ _ conflict_has_manifest_anchors P).
  - exists gs. split; [exact L|]. split; [|exact E].
    intros k g K. exact (PageAt_more_anchors _ _ _ _ _ _ _ _
      conflict_has_manifest_anchors (G k g K)).
  - assert (U := used_ref conflict_manifest current 10 test_rev test_fac 3 4).
    assert (E' : used conflict_manifest current 10 test_rev test_fac 3 4 =
      [mkId 1; mkId 2; mkId 3]) by (vm_compute; reflexivity).
    rewrite E' in U. exact U.
Qed.

Definition incoherent_quote :=
  quote0 (Verified test_fac [mkId 12; mkId 14] [mkId 1; mkId 2; mkId 3]) 28.

Example mutant_verified_without_coherence_refuted :
  ~ (forall m pi t preq e len q,
       PageOK_no_coherence m pi t preq (erev e) (q_aoff q) len (q_page q) ->
       T1_g m pi t preq e len q).
Proof.
  intro H.
  destruct conflict_covered_pages as (Cov & Rel & Can).
  assert (P : PageOK_no_coherence conflict_manifest current 10
    (Some (mkPageRequest test_fac false)) (erev entry) (q_aoff incoherent_quote) 4
    (q_page incoherent_quote)).
  { left. exists [mkId 12; mkId 14], [mkId 1; mkId 2; mkId 3].
    exact (conj eq_refl (conj Cov (conj Rel Can))). }
  destruct (H _ _ _ _ _ _ _ P) as (_ & G & _).
  destruct (G test_fac _ _ eq_refl) as (_ & _ & Coh & _).
  exact (conflict_not_coherent Coh).
Qed.

(* (h) without the revision premise: two revisions, one unit, one aoff. *)
Definition rev_b : RevId := mkId 8.
Definition entry_a := mkEntry (mkId 31) test_rev None (mkId 7) 0 [97] [] [] [] (mkId 9).
Definition entry_b := mkEntry (mkId 32) rev_b None (mkId 8) 0 [98] [] [] [] (mkId 9).
Definition two_revisions := mkManifest 1 [entry_a; entry_b] [].
Definition cite_any := mkRule (mkId 1) AllowRule Any Any Any Any citation Any (mkId 1) 0 28.
Definition ctx_any := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) None.
Definition two_quotes := params all_boundaries
  (mkSk (mkId 7) [SQ qid (mkId 31) 0 1 None; SQ tid (mkId 32) 0 1 None]) provider_parse.
Definition two_revisions_env := mkEnv two_revisions (new_policy [cite_any]) [] [] ctx_any 10.
Definition quote_a :=
  mkQuote qid [97] (mkId 31) 0 1 test_rev (mkId 7) (mkId 9) 0 (mkId 5) (mkId 2) NoClaim 28.
Definition quote_b :=
  mkQuote tid [98] (mkId 32) 0 1 rev_b (mkId 8) (mkId 9) 0 (mkId 5) (mkId 2) NoClaim 28.

Example two_revisions_run :
  gate_a two_quotes two_revisions_env no_payload =
  UnitOk (mkHeader (mkId 7) (mkId 5) (mkId 2) ctx_any 10)
    [mkItem qid KQ (DQ quote_a); mkItem tid KQ (DQ quote_b)].
Proof. vm_compute. reflexivity. Qed.

Example mutant_h_without_revision_refuted :
  ~ (forall p1 p2 env1 env2 u1 u2 out1 out2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2 q1 q2,
       Admissible_a p1 env1 u1 out1 -> out1 = UnitOk h1 items1 ->
       nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
       Admissible_a p2 env2 u2 out2 -> out2 = UnitOk h2 items2 ->
       nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
       env_m env1 = env_m env2 ->
       q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
       q_txt q1 = q_txt q2 /\
       (env_policy env1 = env_policy env2 -> env_t env1 = env_t env2 ->
        forall f ps1 ids1 ps2 ids2,
          q_page q1 = Verified f ps1 ids1 -> q_page q2 = Verified f ps2 ids2 -> ps1 = ps2)).
Proof.
  intro H.
  destruct (H _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ _ _ _ quote_a quote_b
    (T4 two_quotes two_revisions_env no_payload) two_revisions_run eq_refl
    (T4 two_quotes two_revisions_env no_payload) two_revisions_run eq_refl
    eq_refl eq_refl eq_refl) as (E & _).
  discriminate E.
Qed.

(* (h′) without K4 on the union: the A1-F01 pair is a counterexample. *)
Example mutant_h'_without_K4_refuted :
  ~ (forall p1 p2 env1 env2 u1 u2 out1 out2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2
         q1 q2 mu,
       Admissible_a p1 env1 u1 out1 -> out1 = UnitOk h1 items1 ->
       nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
       Admissible_a p2 env2 u2 out2 -> out2 = UnitOk h2 items2 ->
       nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
       entries mu = entries (env_m env1) ++ entries (env_m env2) ->
       q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
       q_txt q1 = q_txt q2).
Proof.
  intro H. destruct cross_manifest_runs as (R1 & R2 & _).
  assert (E := H _ _ _ _ _ _ _ _ _ _ _ _ 0 0 _ _ _ _
    (frag_quote [98] (mkId 21) 1) (frag_quote [99] (mkId 22) 0)
    (mkManifest 1 (entries left_only ++ entries right_only) [])
    (T4 _ _ _) R1 eq_refl (T4 _ _ _) R2 eq_refl eq_refl eq_refl eq_refl eq_refl).
  discriminate E.
Qed.

(* Synthetic semantic witnesses. These do not establish W7 non-vacuity. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec
  BoundarySpec PolicySpec GenericSpec PageSpec InputSpec PepSpec SegSpec
  AdmissibleA ExamplesA.
Import ListNotations.

Example outside_SQ_false :
  ~ AdmQ p0 manifest current ctx 10 translation_item (quote0 verified0 28).
Proof. cbn [translation_item AdmQ]; auto. Qed.

Example outside_ST_false :
  ~ AdmT_a p0 (env manifest current [old_policy] [record0]) body [] 0
    (quote_item page_request) (trans0 test_provider 14).
Proof. cbn [quote_item AdmT_a]; auto. Qed.

Example no_request_no_claim :
  PageOK manifest current 10 None test_rev 3 4 NoClaim.
Proof. reflexivity. Qed.

Example no_request_verified_impossible :
  ~ PageOK manifest current 10 None test_rev 3 4 verified0.
Proof. cbn [PageOK verified0]; discriminate. Qed.

Definition conflict_manifest := snapshot [left_anchor; right_anchor; conflicting].

(* Direct witnesses in the positional relation, not cover=None. *)
Lemma conflict_left_page :
  PageAt conflict_manifest current 10 test_rev test_fac 4 (mkId 12).
Proof.
  exists left_anchor. split.
  - unfold Live. cbn [conflict_manifest snapshot left_anchor anchor current new_policy].
    split; [simpl; auto|]. split; [reflexivity|]. split.
    + unfold RevA, revoked_at; simpl; intros (? & H & _); contradiction.
    + split; reflexivity.
  - split; [change (3 <= 4 < 5); lia|reflexivity].
Qed.

Lemma conflict_other_page :
  PageAt conflict_manifest current 10 test_rev test_fac 4 (mkId 99).
Proof.
  exists conflicting. split.
  - unfold Live. cbn [conflict_manifest snapshot conflicting anchor current new_policy].
    split; [simpl; auto|]. split; [reflexivity|]. split.
    + unfold RevA, revoked_at; simpl; intros (? & H & _); contradiction.
    + split; reflexivity.
  - split; [change (4 <= 4 < 6); lia|reflexivity].
Qed.

Lemma conflict_not_coherent :
  ~ PgCoh conflict_manifest current 10 test_rev test_fac 3 4.
Proof.
  intro C.
  assert (S : InSpan 3 4 4) by (unfold InSpan; lia).
  specialize (C 4 (mkId 12) (mkId 99) S conflict_left_page conflict_other_page).
  discriminate.
Qed.

Example conflict_fallback_semantic :
  PageOK conflict_manifest current 10 (Some (mkPageRequest test_fac true))
    test_rev 3 4 (TextOnly test_fac).
Proof.
  cbn [PageOK requested_fac fallback]. right.
  split; [reflexivity|]. split; [reflexivity|].
  intros [_ C]. exact (conflict_not_coherent C).
Qed.

Example conflict_without_fallback_semantic :
  forall pg, ~ PageOK conflict_manifest current 10
    (Some (mkPageRequest test_fac false)) test_rev 3 4 pg.
Proof.
  intros pg H. cbn [PageOK requested_fac fallback] in H.
  destruct H as [(_ & _ & _ & (_ & C) & _)|(_ & F & _)]; [exact (conflict_not_coherent C)|discriminate].
Qed.

Example duplicate_canonical_ids_rejected :
  forall P, ~ CanonSet AnchorLt [mkId 2; mkId 2] P.
Proof.
  intros P [S _]. change (2 < 2 /\ True) in S. lia.
Qed.

Example duplicate_payload_semantic :
  forall b tp, ~ AT2 p0 (body ++ body) tid b tp.
Proof.
  intros b tp (C & _). vm_compute in C. discriminate.
Qed.

Example duplicate_record_semantic :
  forall r, ~ AT3 (env manifest current [old_policy] [record0;record0])
    (mkTP (mkId 9) (mkId 4)) r.
Proof. intros r (C & _). vm_compute in C. discriminate. Qed.

Example non_earlier_basis_semantic :
  forall xs q, ~ AT1 xs 0 0 qid q.
Proof. intros xs q (L & _); lia. Qed.

(* One Allow is revoked, the other remains live; prove the Prop directly. *)
Definition other_cite := assume_allow 4 citation Any 28.
Definition two_allow_policy := mkPolicy (mkId 2) 8 30 [cite;other_cite]
  [(mkId 1,10)] [] [] [] [].

Example second_allow_still_permitted :
  Permitted two_allow_policy (citation_req ctx test_rev 10).
Proof.
  unfold Permitted. split.
  - unfold RevO, revoked_at; simpl; intros (? & I & _); contradiction.
  - split.
    + exists other_cite. unfold LiveAllow. split.
      * simpl; auto.
      * split; [reflexivity|]. split.
        -- unfold matches, m, mo; simpl; tauto.
        -- split.
           ++ change (0 <= 10 < 28); lia.
           ++ unfold RevB, revoked_at; simpl.
              intros (theta & [E|[]] & _); discriminate.
    + intros (r & I & E & _). simpl in I.
      destruct I as [<-|[<-|[]]]; discriminate.
Qed.

(* Explicit semantic lease witness, without lease or leaseQ. *)
Definition short_anchor_policy := mkPolicy (mkId 1) 0 30 [] [] [] []
  [(mkId 3,12)] [].
Definition anchor_req := citation_req ctx test_rev 10.

Example anchor_event_caps_quote_lease :
  LeaseQOK short_anchor_policy anchor_req (eid entry) (fun a => a = mkId 3) 12.
Proof.
  exists 30. split.
  - unfold LeaseOK, MinOK. simpl.
    split; [lia|]. split.
    + intros b C _. unfold Chg in C. simpl in C.
      destruct C as [(r & I & _)|[(k & I & _)|I]]; contradiction.
    + left; reflexivity.
  - unfold MinOK. simpl. split; [lia|]. split.
    + intros b C _. unfold ChgK in C. simpl in C.
      destruct C as [I|(a & I & _)]; [contradiction|].
      destruct I as [E|[]]. inversion E; lia.
    + right. split.
      * unfold ChgK. right. exists (mkId 3); simpl; auto.
      * lia.
Qed.

Lemma AT8_inherits_quote_lease : forall id qr q r vT vD tr,
  AT8 id qr q r vT vD tr -> tr_vu tr <= q_vu q.
Proof.
  intros id qr q r vT vD tr E. unfold AT8 in E.
  rewrite E. simpl. apply Nat.le_min_r.
Qed.

Example fallback_anchor_set_keeps_conflicting_anchor :
  QuoteAnchorSet conflict_manifest current 10 (Some (mkPageRequest test_fac true))
    test_rev 3 4 (aid conflicting).
Proof.
  cbn [QuoteAnchorSet requested_fac].
  exists conflicting. split.
  - unfold Live. split.
    + unfold conflict_manifest, snapshot; simpl; auto.
    + split; [reflexivity|]. split.
      * unfold RevA, revoked_at; simpl; intros (? & H & _); contradiction.
      * split; reflexivity.
  - split; [reflexivity|]. exists 4. split; [change (4 <= 4 < 6)|change (3 <= 4 < 7)]; lia.
Qed.

Example overlap_violates_partition :
  ~ Partition [mkSeg 0 2 [97]; mkSeg 1 1 [98]] 2.
Proof.
  intros (_ & H & _).
  assert (L : 1 < 2) by lia.
  destruct (H 1 L) as (k & P & U).
  assert (A : SegAt [mkSeg 0 2 [97]; mkSeg 1 1 [98]] 1 0).
  { exists (mkSeg 0 2 [97]); split; [reflexivity|unfold InSpan; simpl; lia]. }
  assert (B : SegAt [mkSeg 0 2 [97]; mkSeg 1 1 [98]] 1 1).
  { exists (mkSeg 1 1 [98]); split; [reflexivity|unfold InSpan; simpl; lia]. }
  pose proof (U 0 A); pose proof (U 1 B); lia.
Qed.

Definition only_relative_one : gbw_type :=
  fun _ _ _ i => Some (i =? 1).
Example relative_boundary_good :
  BoundaryOK only_relative_one entry 1.
Proof. left; reflexivity. Qed.
Example absolute_coordinate_is_not_relative :
  ~ BoundaryOK only_relative_one entry (base entry + 1).
Proof. intros [H|[H _]]; discriminate. Qed.

Lemma AT7_requires_derived_display : forall e q r vT vD,
  AT7 e q r vT vD ->
  Permitted (env_policy e) (display_req (env_c e) (q_rev q) (rec_prov r) (env_t e)).
Proof. intros e q r vT vD H. exact (proj1 (proj2 (proj2 H))). Qed.

(* Direct semantic anchors: exact text and absolute coordinates cannot be
   replaced with mere length/range checks even if algorithm and proof agree. *)
Definition forged_quote := mkQuote qid [0;1614;1578;1587] (eid entry) 0 4
  test_rev (eobj entry) (orig entry) 3 (mkId 5) (mkId 2) verified0 28.
Definition shifted_quote := mkQuote qid source (eid entry) 0 4
  test_rev (eobj entry) (orig entry) 4 (mkId 5) (mkId 2) verified0 28.

Example exact_quote_decomposition :
  AQ3 entry 0 4 (quote0 verified0 28).
Proof. exists [],[]. split; [reflexivity|split; reflexivity]. Qed.

Example forged_text_rejected :
  ~ AQ3 entry 0 4 forged_quote.
Proof.
  intros (y & z & EQ & LY & _).
  destruct y as [|h ys]; [|discriminate LY].
  change ([1576;1614;1578;1587] = [0;1614;1578;1587] ++ z) in EQ.
  discriminate EQ.
Qed.

Example shifted_absolute_coordinate_rejected :
  ~ AQ7 p0 manifest current qid (eid entry) 0 4 entry shifted_quote.
Proof.
  intro H. unfold AQ7 in H. decompose [and] H.
  assert (E : q_aoff shifted_quote = base entry + 0) by assumption.
  discriminate E.
Qed.

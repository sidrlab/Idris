(* Candidate proof scripts for A1-r5 L11.2. The semantic layer itself
   does not import this module. No gate-specific algorithm is used here. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types W2Types PolicyTypes TextSpec ManifestSpec
  BoundarySpec PolicySpec GenericSpec PageSpec InputSpec PepSpec SegSpec
  AdmissibleA GenericRefl PageRefl PolicyRefl ManifestRefl InputAlg InputRefl TextRefl.
Import ListNotations.

Lemma PageOK_unique : forall m pi t preq rv s n a b,
  PageOK m pi t preq rv s n a -> PageOK m pi t preq rv s n b -> a = b.
Proof.
  intros m pi t [pr|] rv s n a b H J.
  - cbn [PageOK] in H, J.
    destruct H as [(ps & ids & E & C & P & A)| (E & F & N)];
    destruct J as [(ps' & ids' & E' & C' & P' & A')| (E' & F' & N')].
    + assert (ps = ps') by (eapply L3_3; [exact (proj2 C)|exact P|exact P']).
      assert (ids = ids').
      { eapply (LG_2 AnchorLt).
        - unfold AnchorLt; intros; lia.
        - unfold AnchorLt; intros; lia.
        - exact A.
        - exact A'. }
      congruence.
    + exfalso; exact (N' C).
    + exfalso; exact (N C').
    + congruence.
  - cbn [PageOK] in H, J; congruence.
Qed.

Lemma AQ3_index : forall e off len q i,
  AQ3 e off len q -> i < len ->
  nth_error (q_txt q) i = nth_error (txt e) (off+i).
Proof.
  intros e off len q i (y & z & E & Y & Q) I.
  rewrite E, nth_error_app2 by lia.
  replace (off + i - length y) with i by lia.
  rewrite nth_error_app1 by lia. reflexivity.
Qed.

Lemma AQ3_unique : forall e off len q1 q2,
  AQ3 e off len q1 -> AQ3 e off len q2 -> q_txt q1 = q_txt q2.
Proof.
  intros e off len q1 q2 H J.
  assert (L1 : length (q_txt q1) = len) by (destruct H as (? & ? & ? & ? & ?); assumption).
  assert (L2 : length (q_txt q2) = len) by (destruct J as (? & ? & ? & ? & ?); assumption).
  apply list_index_ext; [lia|].
  intros i I. rewrite (AQ3_index e off len q1 i H) by lia.
  rewrite (AQ3_index e off len q2 i J) by lia. reflexivity.
Qed.

Lemma LeaseQOK_unique : forall pi rq ev P v w,
  LeaseQOK pi rq ev P v -> LeaseQOK pi rq ev P w -> v = w.
Proof.
  intros pi rq ev P v w (a & A & V) (b & B & W).
  assert (a = b) by (unfold LeaseOK in A, B; eapply MinOK_unique; eauto).
  subst b. eapply MinOK_unique; eauto.
Qed.

Theorem L11_2_Q : forall p m pi c t s q1 q2,
  AdmQ p m pi c t s q1 -> AdmQ p m pi c t s q2 -> q1 = q2.
Proof.
  intros p m pi c t [id ev off len preq|id qr|id tag bytes] q1 q2 H J;
    cbn [AdmQ] in H, J; try contradiction.
  destruct H as (e & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  destruct J as (f & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  destruct A1 as (Ie & Ee & Ue & Re).
  destruct B1 as (If & Ef & Uf & Rf).
  assert (f = e) by (apply Ue; assumption). subst f.
  assert (Et : q_txt q1 = q_txt q2) by (eapply AQ3_unique; eauto).
  unfold AQ7 in A7, B7. decompose [and] A7; decompose [and] B7.
  assert (Es : q_aoff q1 = q_aoff q2) by congruence.
  assert (Ep : q_page q1 = q_page q2).
  { unfold AQ8 in A8, B8. rewrite Es in A8. eapply PageOK_unique; eauto. }
  assert (Ev : q_vu q1 = q_vu q2).
  { unfold AQ9 in A9, B9. rewrite Es in A9. eapply LeaseQOK_unique; eauto. }
  destruct q1, q2; cbn in *; congruence.
Qed.

(* Singleton multiplicity, not mere membership. Reflection of key selection
   is used only to prove the uniqueness proposition, never in AdmT_a. *)
Lemma AT2_unique : forall p payload id b b' tp tp',
  AT2 p payload id b tp -> AT2 p payload id b' tp' -> b = b' /\ tp = tp'.
Proof.
  intros p payload id b b' tp tp' (N & I & D) (N' & I' & D').
  assert (E : payload_rows id payload = [(id,b)]).
  { apply L10_4_payload. simpl; auto. }
  assert (E' : payload_rows id payload = [(id,b')]).
  { apply L10_4_payload. simpl; auto. }
  assert (b = b') by congruence. subst b'. split; congruence.
Qed.

Lemma AT3_unique : forall e tp r r',
  AT3 e tp r -> AT3 e tp r' -> r = r'.
Proof.
  intros e tp r r' (N & I & R) (N' & I' & R').
  assert (E : record_rows (tp_proc tp) (env_o e) = [r])
    by (apply L10_4_record; auto).
  assert (E' : record_rows (tp_proc tp) (env_o e) = [r'])
    by (apply L10_4_record; auto).
  congruence.
Qed.

Theorem L11_2_T : forall p e payload items i s tr1 tr2,
  NoDup (map item_pid items) ->
  AdmT_a p e payload items i s tr1 ->
  AdmT_a p e payload items i s tr2 -> tr1 = tr2.
Proof.
  intros p e payload items i [id ev off len preq|id qr|id tag bytes] tr1 tr2 ND H J;
    cbn [AdmT_a] in H, J; try contradiction.
  destruct H as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
  destruct J as (j' & q' & b' & tp' & r' & src' & vT' & vD' & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
  destruct A1 as (JI & JQ). destruct B1 as (JI' & JQ').
  assert (E : mkItem qr KQ (DQ q) = mkItem qr KQ (DQ q')).
  { eapply nodup_map_unique with (f := item_pid) (l := items).
    - exact ND.
    - eapply nth_error_In; exact JQ.
    - eapply nth_error_In; exact JQ'.
    - reflexivity. }
  assert (q = q') by congruence. subst q'.
  destruct (AT2_unique p payload id b b' tp tp' A2 B2) as [Eb Etp].
  subst b'; subst tp'.
  assert (r = r') by (eapply AT3_unique; eauto). subst r'.
  assert (Es : tr_segs tr1 = tr_segs tr2) by (unfold AT5 in A5, B5; congruence).
  unfold AT7 in A7, B7.
  destruct A7 as (_ & LT & _ & LD). destruct B7 as (_ & LT' & _ & LD').
  assert (vT = vT') by (unfold LeaseOK in LT, LT'; eapply MinOK_unique; eauto).
  assert (vD = vD') by (unfold LeaseOK in LD, LD'; eapply MinOK_unique; eauto).
  subst vT'; subst vD'. unfold AT8 in A8, B8. congruence.
Qed.

(* L11.2's exact NoDup premise follows from the independent unit alignment. *)
Lemma admissible_items_nodup : forall p e u h items,
  Admissible_a p e u (UnitOk h items) -> NoDup (map item_pid items).
Proof.
  intros p e u h items H.
  destruct (H h items eq_refl) as (sk & _ & A & _ & M & _).
  destruct A as (_ & _ & _ & _ & WF).
  destruct WF as (ND & _).
  pose proof (f_equal (map (@fst PropId Kind)) M) as F.
  rewrite !map_map in F.
  change (map item_pid items = map pid (sk_items sk)) in F.
  now rewrite F.
Qed.

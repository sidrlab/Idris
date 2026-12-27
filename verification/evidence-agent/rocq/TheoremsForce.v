(* W9. The force of a report: BIND, ANS, CLOSE, LOC, SET, AUTH, TRUST and ROT of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63), for every registry and every
   parameter. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec AdmissibleA ReviewSpec
  ReviewAlg ReviewRefl.
Import ListNotations.

(* ---------- BIND ---------- *)
Theorem BIND q1 r1 g1 q2 r2 g2 : canonT q1 r1 g1 = canonT q2 r2 g2 ->
  (q_rev q1, q_aoff q1, q_len q1, q_txt q1) = (q_rev q2, q_aoff q2, q_len q2, q_txt q2) /\
  (rec_tlang r1, rec_prov r1, rec_mver r1, rec_gl r1) =
  (rec_tlang r2, rec_prov r2, rec_mver r2, rec_gl r2) /\ g1 = g2.
Proof. unfold canonT. intro H. inversion H. repeat split; congruence. Qed.

(* The claim of a released translation is a function of the released unit. *)
Theorem claim_of_the_unit id qr q r vT vD tr : AT8 id qr q r vT vD tr ->
  canonT q r (tr_segs tr) = mkCC (tr_rev tr) (tr_aoff tr) (tr_len tr) (q_txt q) (tr_tlang tr)
    (tr_segs tr) (tr_prov tr) (tr_mver tr) (tr_gl tr).
Proof. intro H. rewrite H. reflexivity. Qed.

(* ---------- ANS ---------- *)
(* If no objection is in force, every objection has a trusted event that names it, and a
   replacement stands on an Accept in force. *)
Theorem every_objection_is_answered p pi g d l : (forall rp, ~ NegOn p pi g d l rp) ->
  forall w rp, Objection p pi g d l w rp -> Answered p pi g d l rp.
Proof.
  intros N w rp O. destruct (existsb (answersb p pi g d l rp) (reg_rows g)) eqn:S.
  - now apply answered_ref.
  - exfalso. apply (N rp). split; [now exists w|]. intro H. apply answered_ref in H. congruence.
Qed.

(* ---------- CLOSE ---------- *)
(* Any number of rows joins the registry. If none of them is a trusted Accept or a trusted event on
   an objection, no Accept gains force and no objection loses it. The identifier of the policy in the
   registry has no part in the force. *)
Theorem only_an_opening_row_opens p pi g g' new d l :
  reg_editors g' = reg_editors g -> reg_rows g' = reg_rows g ++ new ->
  (forall x, In x new -> ~ Opens p pi g' d l x) ->
  (forall rp, AccOn p pi g' d l rp -> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi g d l rp -> NegOn p pi g' d l rp).
Proof.
  destruct g as [q eds rows], g' as [q' eds' rows']. cbn [reg_editors reg_rows]. intros -> -> N.
  set (g := mkRegistry q eds rows) in *. set (g' := mkRegistry q' eds (rows ++ new)) in *.
  assert (forall y, In y (reg_rows g) -> In y (reg_rows g')) as Up
    by (intros y I; apply in_or_app; now left).
  assert (forall w rp, Objection p pi g d l w rp -> Objection p pi g' d l w rp) as Ob
    by (intros w rp [[I D] H]; split; [split; [now apply Up|exact D]|exact H]).
  assert (forall rp, AccOn p pi g' d l rp -> AccOn p pi g d l rp) as Acc.
  { intros rp [w [[I D] [V [T [K O]]]]]. simpl in I. apply in_app_or in I. exists w.
    destruct I as [I|I]; [|exfalso; apply (N _ I); now split].
    split; [now split|]. split; [exact V|]. split; [exact T|]. split.
    - intros [w' [e [[J Q] H]]]. apply K. exists w', e. split; [split; [now apply Up|exact Q]|exact H].
    - intros [w' [o [J H]]]. apply O. exists w', o. split; [now apply Up|exact H]. }
  split; [exact Acc|]. intros rp [[w O] S]. split; [exists w; now apply Ob|].
  intros [w' [e [[J Q] [T C]]]]. simpl in J. apply in_app_or in J. destruct J as [J|J].
  - apply S. exists w', e. split; [now split|]. split; [exact T|].
    destruct C as [C|[a [C A]]]; [now left|right]. exists a. split; [exact C|now apply Acc].
  - apply (N _ J). exists w, rp. split; [now apply Ob|]. now split.
Qed.

(* ---------- LOC ---------- *)
Section Local.
Variables (p : ReviewParams) (pi : Policy) (g g' : Registry) (d : Digest) (l : Lang).
Hypothesis same_editors : reg_editors g' = reg_editors g.
(* Both registries have the same rows about the report rp: its own rows and the events that name it. *)
Definition SameOn (rp : Report) : Prop :=
  (forall w, In (RowR w rp) (reg_rows g') <-> In (RowR w rp) (reg_rows g)) /\
  (forall w e, ec_target (ev_core e) = repid rp ->
    (In (RowE w e) (reg_rows g') <-> In (RowE w e) (reg_rows g))).
(* And the same negative reports of the reviewer who on the claim d. *)
Definition SameBy (who : ReviewerId) : Prop := forall w rp, rc_claim (rep_core rp) = d ->
  rc_verdict (rep_core rp) <> Accept -> rc_reviewer (rep_core rp) = who ->
  (In (RowR w rp) (reg_rows g') <-> In (RowR w rp) (reg_rows g)).

Lemma revk_same k : RevK pi g' k <-> RevK pi g k.
Proof. unfold RevK. now rewrite same_editors. Qed.
Lemma trusted_same L who pr k l0 w : Trusted pi g' L who pr k l0 w <-> Trusted pi g L who pr k l0 w.
Proof.
  unfold Trusted. split; intros [a [G [C [W V]]]]; exists a; repeat split; try easy;
    intro R; now apply V, revk_same.
Qed.
Lemma knownE_same e rp : KnownE p pi g' e rp l <-> KnownE p pi g e rp l.
Proof. unfold KnownE, Right. now rewrite same_editors. Qed.
Lemma trustE_same w e rp : TrustE p pi g' w e rp l <-> TrustE p pi g w e rp l.
Proof.
  unfold TrustE, Right. rewrite same_editors.
  split; intros [S [L [R T]]]; (split; [exact S|]); exists L; (split; [exact R|]);
    now apply trusted_same.
Qed.
Lemma trustR_same w rp : TrustR p pi g' w rp l <-> TrustR p pi g w rp l.
Proof. unfold TrustR. now rewrite trusted_same. Qed.
Lemma named_same w e rp : SameOn rp -> (Named g' w e rp <-> Named g w e rp).
Proof. intros [_ E]. unfold Named. split; intros [J Q]; (split; [now apply E|exact Q]). Qed.
Lemma objection_same w rp : SameOn rp ->
  (Objection p pi g' d l w rp <-> Objection p pi g d l w rp).
Proof.
  intros [R _]. unfold Objection, Listed. split; intros [[I D] H];
    (split; [split; [now apply R|exact D]|exact H]).
Qed.
Lemma disowned_same w rp : rc_claim (rep_core rp) = d -> SameBy (rc_reviewer (rep_core rp)) ->
  (Disowned p pi g' w rp <-> Disowned p pi g w rp).
Proof.
  intros D B. split; intros [w' [o (I & C & W & V & H)]]; exists w', o; rewrite D in C;
    (split; [now apply (B w' o C V W)|]); now rewrite D.
Qed.

(* An Accept depends also on the negative reports of its author. *)
Theorem accept_is_local rp : SameOn rp -> SameBy (rc_reviewer (rep_core rp)) ->
  (AccOn p pi g' d l rp <-> AccOn p pi g d l rp).
Proof.
  intros R B. unfold AccOn. split; intros [w [[I D] [V [T [K O]]]]]; exists w;
    (split; [split; [now apply (proj1 R)|exact D]|]); (split; [exact V|]);
    (split; [now apply trustR_same|]); (split; [|now rewrite (disowned_same w rp D B) in *]).
  - intros [w' [e [N H]]]. apply K. exists w', e.
    split; [now apply named_same|now apply knownE_same].
  - intros [w' [e [N H]]]. apply K. exists w', e.
    split; [now apply named_same|now apply knownE_same].
Qed.

(* An objection depends also on the Accept that replaces it. The address of a value a is a free field, so the
   premise is about the reports with the address new that stand in one of the two registries. A negative report
   answers no objection, so of these reports only an Accept is asked for anything. *)
Theorem objection_is_local rp : SameOn rp ->
  (forall w e a, Named g w e rp -> ec_act (ev_core e) = Supersede (repid a) ->
    (exists w', In (RowR w' a) (reg_rows g) \/ In (RowR w' a) (reg_rows g')) ->
    rc_verdict (rep_core a) = Accept -> SameOn a /\ SameBy (rc_reviewer (rep_core a))) ->
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros R X.
  assert (Answered p pi g' d l rp <-> Answered p pi g d l rp) as St.
  { split; intros [w [e [N [T C]]]]; exists w, e.
    - assert (Named g w e rp) as M by now apply named_same. split; [exact M|].
      split; [now apply trustE_same|]. destruct C as [C|[a [C A]]]; [now left|right].
      exists a. split; [exact C|]. pose proof A as [w' [[I _] [[V _] _]]].
      destruct (X w e a M C (ex_intro _ w' (or_intror I)) V). now apply accept_is_local.
    - split; [now apply named_same|]. split; [now apply trustE_same|].
      destruct C as [C|[a [C A]]]; [now left|right]. exists a. split; [exact C|].
      pose proof A as [w' [[I _] [[V _] _]]].
      destruct (X w e a N C (ex_intro _ w' (or_introl I)) V). now apply accept_is_local. }
  unfold NegOn. rewrite St. split; intros [[w O] N]; (split; [|exact N]); exists w;
    now apply objection_same.
Qed.
End Local.

(* ---------- SET ---------- *)
(* The order and the repetition of the rows do not matter. *)
Theorem rows_are_a_set p pi g g' d l rp : reg_editors g' = reg_editors g ->
  (forall x, In x (reg_rows g') <-> In x (reg_rows g)) ->
  (AccOn p pi g' d l rp <-> AccOn p pi g d l rp) /\
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros E S.
  assert (forall r, SameOn g g' r) as A by (intro r; split; intros; apply S).
  assert (forall who, SameBy g g' d who) as B by (intros who w r _ _ _; apply S).
  split; [now apply accept_is_local|]. apply objection_is_local; auto.
Qed.

(* ---------- S7. L1 are the previous entries, L2 the new ones ---------- *)
(* The row x is signed by the key that it names. *)
Definition SignedRow (p : ReviewParams) (x : RegRow) : Prop := match x with
  | RowR _ rp => rv_sig_ok p (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) = true
  | RowE _ e => rv_sig_ok p (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e) = true end.
Lemma kept_holds rows a b who pr k : Kept rows a b -> (Holds who pr k a <-> Holds who pr k b).
Proof. unfold Kept, Holds. intros [[E1 [E2 E3]] _]. rewrite E1, E2, E3. tauto. Qed.

Lemma kept_grants rows L L1 who pr k : Forall2 (Kept rows) L L1 ->
  Forall2 (Kept rows) (grants L who pr k) (grants L1 who pr k).
Proof.
  induction 1 as [|a b L L1 K _ IH]; [constructor|].
  pose proof (kept_holds _ _ _ who pr k K) as E. unfold grants in *. simpl.
  destruct (holds_dec who pr k a), (holds_dec who pr k b); try tauto; now constructor.
Qed.

Lemma kept_in rows L L1 a : Forall2 (Kept rows) L L1 -> In a L ->
  exists b, In b L1 /\ Kept rows a b.
Proof.
  induction 1 as [|x y L L1 K _ IH]; [easy|]. intros [->|I].
  - exists y. split; [now left|exact K].
  - destruct (IH I) as [b [J Kb]]. exists b. split; [now right|exact Kb].
Qed.

Lemma kept_covers rows M M' l : Forall2 (Kept rows) M M' ->
  (exists b, In b M' /\ m (auth_tl b) l) -> exists a, In a M /\ m (auth_tl a) l.
Proof.
  induction 1 as [|a b M M' K _ IH]; intros [c [I C]]; [easy|]. destruct I as [<-|I].
  - exists a. split; [now left|]. destruct K as [_ [T _]]. now rewrite <- T.
  - destruct IH as [x [J D]]; [now exists c|]. exists x. split; [now right|exact D].
Qed.

Lemma new_entries rows L L1 L2 : Extends rows L L1 L2 -> skipn (length L) (L1 ++ L2) = L2.
Proof.
  intros [F _]. rewrite (Forall2_length F), skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Section Entries.
Variables (p : ReviewParams) (pi pi' : Policy) (g g' : Registry).
Variables (A1 A2 E1 E2 : list AuthEntry).
Hypothesis same_rows : reg_rows g' = reg_rows g.
Hypothesis auth_is : auth pi' = A1 ++ A2.
Hypothesis edit_is : reg_editors g' = E1 ++ E2.
Hypothesis auth_step : Extends (reg_rows g) (auth pi) A1 A2.
Hypothesis edit_step : Extends (reg_rows g) (reg_editors g) E1 E2.

Lemma known_grows L L1 L2 who pr k l : Extends (reg_rows g) L L1 L2 ->
  Known L who pr k l -> Known (L1 ++ L2) who pr k l.
Proof.
  intros [F _] [a [I C]]. apply in_grants in I. destruct I as [I H].
  destruct (kept_in _ _ _ _ F I) as [b [J K]]. exists b. split.
  - apply in_grants. split; [apply in_or_app; now left|now apply (kept_holds _ _ _ who pr k K)].
  - destruct K as [_ [T _]]. now rewrite T.
Qed.

Lemma revk_grows k : RevK pi g k -> RevK pi' g' k.
Proof.
  intros [a [I [K R]]]. apply in_app_or in I.
  assert (exists b, In b (auth pi' ++ reg_editors g') /\ Kept (reg_rows g) a b) as [b [J Q]].
  { destruct auth_step as [F _], edit_step as [G _]. rewrite auth_is, edit_is.
    destruct I as [I|I]; [destruct (kept_in _ _ _ _ F I) as [b [J Q]]|
                          destruct (kept_in _ _ _ _ G I) as [b [J Q]]];
      exists b; split; auto; rewrite !in_app_iff; tauto. }
  exists b. destruct Q as [[_ [_ E]] [_ [_ [_ V]]]]. repeat split; [exact J|congruence|].
  destruct V as [V|V]; congruence.
Qed.

(* A new entry and a new end of an entry lie after every row, so they give no trust to it. *)
Lemma trusted_shrinks L L1 L2 who pr k l w : Extends (reg_rows g) L L1 L2 ->
  (exists x, In x (reg_rows g) /\ row_w x = w) ->
  Trusted pi' g' (L1 ++ L2) who pr k l w -> Trusted pi g L who pr k l w.
Proof.
  intros [F N] [x [Ix Wx]] [b [G [C [W V]]]].
  assert (~ RevK pi g k) as V' by (intro R; now apply V, revk_grows).
  assert (In b (grants (L1 ++ L2) who pr k)) as Ib by (rewrite G; now left).
  assert (grants (L1 ++ L2) who pr k = grants L1 who pr k ++ grants L2 who pr k) as S
    by apply filter_app.
  rewrite S in G. apply in_grants in Ib. destruct Ib as [Ib H].
  assert (grants L2 who pr k = []) as Z.
  { destruct (grants L2 who pr k) as [|c rest] eqn:Q; [reflexivity|]. exfalso.
    assert (In c (grants L2 who pr k)) as Ic by (rewrite Q; now left).
    assert (c = b) as ->.
    { destruct (grants L1 who pr k) as [|y [|z r]]; simpl in G; inversion G; subst; easy. }
    apply in_grants in Ic. specialize (N b (proj1 Ic) x Ix). lia. }
  rewrite Z, app_nil_r in G. pose proof (kept_grants _ _ _ who pr k F) as K. rewrite G in K.
  inversion K as [|a b' M M' Q T]; subst. inversion T; subst.
  destruct Q as [_ [Q1 [Q2 [Q3 _]]]].
  exists a. split; [easy|]. rewrite <- Q1. repeat split; try easy; try lia.
Qed.

Lemma knownR_grows rp l : KnownR p pi rp l -> KnownR p pi' rp l.
Proof. intros [S K]. split; [exact S|]. rewrite auth_is. eapply known_grows; eauto. Qed.
Lemma trustR_shrinks w rp l : In (RowR w rp) (reg_rows g) ->
  TrustR p pi' g' w rp l -> TrustR p pi g w rp l.
Proof.
  intros I [S T]. split; [exact S|]. rewrite auth_is in T.
  apply (trusted_shrinks _ _ _ _ _ _ _ _ auth_step); [now exists (RowR w rp)|exact T].
Qed.
Lemma knownE_grows e rp l : KnownE p pi g e rp l -> KnownE p pi' g' e rp l.
Proof.
  intros [S [L [R K]]]. split; [exact S|]. destruct R as [[-> A]| ->].
  - exists (auth pi'). split; [now left|]. rewrite auth_is. eapply known_grows; eauto.
  - exists (reg_editors g'). split; [now right|]. rewrite edit_is. eapply known_grows; eauto.
Qed.
Lemma trustE_shrinks w e rp l : In (RowE w e) (reg_rows g) ->
  TrustE p pi' g' w e rp l -> TrustE p pi g w e rp l.
Proof.
  intros I [S [L [R T]]]. split; [exact S|].
  assert (exists x, In x (reg_rows g) /\ row_w x = w) as X by now exists (RowE w e).
  destruct R as [[-> A]| ->].
  - exists (auth pi). split; [now left|]. rewrite auth_is in T.
    exact (trusted_shrinks _ _ _ _ _ _ _ _ auth_step X T).
  - exists (reg_editors g). split; [now right|]. rewrite edit_is in T.
    exact (trusted_shrinks _ _ _ _ _ _ _ _ edit_step X T).
Qed.

Lemma disowned_grows w rp : Disowned p pi g w rp -> Disowned p pi' g' w rp.
Proof.
  intros [w' [o (I & C & W & V & [S (a & J & A)] & H)]]. exists w', o. rewrite same_rows.
  do 4 (split; [assumption|]). split; [split; [exact S|]|exact H].
  destruct auth_step as [F _]. destruct (kept_in _ _ _ _ F J) as [b [K [[Q1 [_ Q3]] _]]].
  exists b. rewrite auth_is, Q1, Q3. split; [apply in_or_app; now left|exact A].
Qed.
Lemma objection_grows d w rp l :
  Objection p pi g d l w rp -> Objection p pi' g' d l w rp.
Proof.
  intros [[I D] [V K]]. split; [split; [now rewrite same_rows|exact D]|].
  split; [exact V|now apply knownR_grows].
Qed.

(* AUTH without the condition on the triples of the new entries. *)
Lemma authority_by_entries d l :
  (forall rp, AccOn p pi' g' d l rp -> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi g d l rp -> NegOn p pi' g' d l rp).
Proof.
  assert (forall rp, AccOn p pi' g' d l rp -> AccOn p pi g d l rp) as Acc.
  { intros rp [w [[I D] [V [T [N O]]]]]. rewrite same_rows in I. exists w.
    split; [now split|]. split; [exact V|]. split; [now apply trustR_shrinks|]. split.
    - intros [w' [e [[J E] K]]]. apply N. exists w', e. split.
      + split; [now rewrite same_rows|exact E].
      + now apply knownE_grows.
    - intro H. now apply O, disowned_grows. }
  split; [exact Acc|]. intros rp [[w O] N]. split; [exists w; now apply objection_grows|].
  intros [w' [e [[J E] [T C]]]]. rewrite same_rows in J. apply N. exists w', e.
  split; [now split|]. split; [now apply trustE_shrinks|].
  destruct C as [C|[rp' [C A]]]; [now left|right]. exists rp'. split; [exact C|now apply Acc].
Qed.

(* With new triples a row of the registry loses trust only when its key is revoked. *)
Lemma grants_new L1 L2 who pr k : NewTriples L1 L2 -> grants L1 who pr k <> [] ->
  grants (L1 ++ L2) who pr k = grants L1 who pr k.
Proof.
  intros [_ N] H. unfold grants at 1. rewrite filter_app. fold (grants L1 who pr k).
  fold (grants L2 who pr k).
  destruct (grants L2 who pr k) as [|b r] eqn:Q; [apply app_nil_r|]. exfalso.
  assert (In b (grants L2 who pr k)) as J by (rewrite Q; now left).
  apply in_grants in J. destruct J as [J [<- [<- <-]]]. now apply H, N.
Qed.

Lemma trusted_keeps L L1 L2 who pr k l w : Extends (reg_rows g) L L1 L2 -> NewTriples L1 L2 ->
  (exists x, In x (reg_rows g) /\ row_w x = w) ->
  Trusted pi g L who pr k l w -> ~ RevK pi' g' k -> Trusted pi' g' (L1 ++ L2) who pr k l w.
Proof.
  intros [F _] N [x [Ix Wx]] [a [G [C [W _]]]] V.
  pose proof (kept_grants _ _ _ who pr k F) as K. rewrite G in K.
  inversion K as [|a' b M M' Q T Z1 Z2]; subst. inversion T; subst.
  exists b. rewrite grants_new; [|exact N|now rewrite <- Z2].
  destruct Q as [_ [Q1 [Q2 [Q3 _]]]]. rewrite Q1, Q2. repeat split; try easy; try lia.
  destruct Q3 as [E|[_ U]]; [lia|]. exact (U x Ix).
Qed.

Hypothesis auth_fresh : NewTriples A1 A2.
Hypothesis edit_fresh : NewTriples E1 E2.

Lemma trust_by_entries l :
  (forall w rp, In (RowR w rp) (reg_rows g) -> (TrustR p pi' g' w rp l <->
    TrustR p pi g w rp l /\ ~ RevK pi' g' (rc_key (rep_core rp)))) /\
  (forall w e rp, In (RowE w e) (reg_rows g) -> (TrustE p pi' g' w e rp l <->
    TrustE p pi g w e rp l /\ ~ RevK pi' g' (ec_key (ev_core e)))).
Proof.
  split.
  - intros w rp I. split.
    + intro T. split; [now apply trustR_shrinks|]. now destruct T as [_ [a [_ [_ [_ V]]]]].
    + intros [[S T] V]. split; [exact S|]. rewrite auth_is.
      apply (trusted_keeps _ _ _ _ _ _ _ _ auth_step auth_fresh); try easy.
      now exists (RowR w rp).
  - intros w e rp I. split.
    + intro T. split; [now apply trustE_shrinks|].
      now destruct T as [_ [L [_ [a [_ [_ [_ V]]]]]]].
    + intros [[S [L [R T]]] V]. split; [exact S|].
      assert (exists x, In x (reg_rows g) /\ row_w x = w) as X by now exists (RowE w e).
      destruct R as [[-> A]| ->].
      * exists (auth pi'). split; [now left|]. rewrite auth_is.
        now apply (trusted_keeps _ _ _ _ _ _ _ _ auth_step auth_fresh).
      * exists (reg_editors g'). split; [now right|]. rewrite edit_is.
        now apply (trusted_keeps _ _ _ _ _ _ _ _ edit_step edit_fresh).
Qed.

(* No key that has signed a row is newly revoked, and the key of a new entry has signed no row. *)
Hypothesis no_revocation : forall x, In x (reg_rows g) -> SignedRow p x ->
  RevK pi' g' (row_key x) -> RevK pi g (row_key x).
Hypothesis new_keys : forall b x, In b (A2 ++ E2) -> In x (reg_rows g) -> SignedRow p x ->
  auth_key b <> row_key x.

Lemma known_back L L1 L2 who pr x l : Extends (reg_rows g) L L1 L2 ->
  incl L2 (A2 ++ E2) -> In x (reg_rows g) -> SignedRow p x ->
  Known (L1 ++ L2) who pr (row_key x) l -> Known L who pr (row_key x) l.
Proof.
  intros [F _] S I G [b [J C]]. apply in_grants in J. destruct J as [J H].
  apply in_app_or in J. destruct J as [J|J].
  - apply (kept_covers _ _ _ _ (kept_grants _ _ _ who pr (row_key x) F)).
    exists b. split; [now apply in_grants|exact C].
  - exfalso. destruct H as [_ [_ K]]. exact (new_keys b x (S b J) I G K).
Qed.

Lemma rotation_by_entries d l :
  (forall rp, AccOn p pi' g' d l rp <-> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi' g' d l rp <-> NegOn p pi g d l rp).
Proof.
  destruct (authority_by_entries d l) as [Acc Neg].
  destruct (trust_by_entries l) as [TR TE].
  assert (forall w rp, TrustR p pi g w rp l -> ~ RevK pi g (rc_key (rep_core rp))) as VR
    by (intros w rp [_ [a [_ [_ [_ V]]]]]; exact V).
  assert (forall w e rp, TrustE p pi g w e rp l -> ~ RevK pi g (ec_key (ev_core e))) as VE
    by (intros w e rp [_ [L [_ [a [_ [_ [_ V]]]]]]]; exact V).
  assert (forall w e rp, In (RowE w e) (reg_rows g) ->
    KnownE p pi' g' e rp l -> KnownE p pi g e rp l) as Kn.
  { intros w e rp I [S [L [R K]]]. split; [exact S|]. destruct R as [[-> A]| ->].
    - exists (auth pi). split; [now left|]. rewrite auth_is in K.
      now apply (known_back _ _ _ _ _ (RowE w e) l auth_step (incl_appl _ (incl_refl _)) I S).
    - exists (reg_editors g). split; [now right|]. rewrite edit_is in K.
      now apply (known_back _ _ _ _ _ (RowE w e) l edit_step (incl_appr _ (incl_refl _)) I S). }
  assert (forall w rp, Objection p pi' g' d l w rp -> Objection p pi g d l w rp) as Ob.
  { intros w rp [[I D] [V [S K]]]. rewrite same_rows in I. split; [now split|].
    split; [exact V|]. split; [exact S|]. rewrite auth_is in K.
    now apply (known_back _ _ _ _ _ (RowR w rp) l auth_step (incl_appl _ (incl_refl _)) I S). }
  assert (forall rp, AccOn p pi g d l rp -> AccOn p pi' g' d l rp) as Acc'.
  { intros rp [w [[I D] [V [T [N O]]]]]. exists w.
    split; [split; [now rewrite same_rows|exact D]|]. split; [exact V|]. split; [|split].
    - apply TR; [exact I|]. split; [exact T|]. intro R. exact (VR w rp T (no_revocation (RowR w rp) I (proj1 T) R)).
    - intros [w' [e [[J E] K]]]. rewrite same_rows in J. apply N. exists w', e.
      split; [now split|]. now apply (Kn w').
    - intros [w' [o (J & C & W & V' & [S (a & A & R)] & H)]]. rewrite same_rows in J. apply O. exists w', o.
      do 4 (split; [assumption|]). split; [split; [exact S|]|exact H]. rewrite auth_is in A.
      apply in_app_or in A. destruct A as [A|A].
      + destruct auth_step as [F _]. clear - F A R. induction F as [|x y L L1 K _ IH]; [easy|].
        destruct A as [->|A]; [|destruct (IH A) as (c & I & Q); exists c; split; [now right|exact Q]].
        exists x. destruct K as [[Q1 [_ Q3]] _]. rewrite Q1, Q3 in R. split; [now left|exact R].
      + exfalso. apply (new_keys a (RowR w' o)); [apply in_or_app; now left|exact J|exact S|exact (proj2 R)]. }
  split; [intro rp; split; [apply Acc|apply Acc']|]. intro rp. split; [|apply Neg].
  intros [[w O] N]. split; [exists w; now apply Ob|].
  intros [w' [e [[J E] [T C]]]]. apply N. exists w', e.
  split; [split; [now rewrite same_rows|exact E]|]. split.
  - apply TE; [exact J|]. split; [exact T|]. intro R. exact (VE w' e rp T (no_revocation (RowE w' e) J (proj1 T) R)).
  - destruct C as [C|[rp' [C A]]]; [now left|right]. exists rp'. split; [exact C|now apply Acc'].
Qed.
End Entries.


(* ---------- AUTH, TRUST and ROT ---------- *)
Section Lists.
Variables (p : ReviewParams) (pi pi' : Policy) (g g' : Registry).
Hypothesis same_rows : reg_rows g' = reg_rows g.
Hypothesis auth_step : S7 (reg_rows g) (auth pi) (auth pi').
Hypothesis edit_step : S7 (reg_rows g) (reg_editors g) (reg_editors g').

(* A change of the authorities by S7 never opens a translation: it adds no Accept in force and
   removes no objection in force. *)
Theorem authority_never_opens d l :
  (forall rp, AccOn p pi' g' d l rp -> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi g d l rp -> NegOn p pi' g' d l rp).
Proof.
  destruct auth_step as (A1 & A2 & A & Sa & _), edit_step as (E1 & E2 & E & Se & _).
  exact (authority_by_entries p pi pi' g g' A1 A2 E1 E2 same_rows A E Sa Se d l).
Qed.

(* A row that stands in the registry loses trust only when its key is revoked. *)
Theorem trust_until_revoked l :
  (forall w rp, In (RowR w rp) (reg_rows g) -> (TrustR p pi' g' w rp l <->
    TrustR p pi g w rp l /\ ~ RevK pi' g' (rc_key (rep_core rp)))) /\
  (forall w e rp, In (RowE w e) (reg_rows g) -> (TrustE p pi' g' w e rp l <->
    TrustE p pi g w e rp l /\ ~ RevK pi' g' (ec_key (ev_core e)))).
Proof.
  destruct auth_step as (A1 & A2 & A & Sa & Na), edit_step as (E1 & E2 & E & Se & Ne).
  exact (trust_by_entries p pi pi' g g' A1 A2 E1 E2 A E Sa Se Na Ne l).
Qed.

(* S7 keeps every earlier entry at its place, so the new entries of a list are those after the first
   length L of them. A revocation is new if it takes a key that has signed a row and had not been revoked. *)
Theorem rotation_changes_nothing d l :
  (forall x, In x (reg_rows g) -> SignedRow p x -> RevK pi' g' (row_key x) -> RevK pi g (row_key x)) ->
  (forall b x, In b (skipn (length (auth pi)) (auth pi') ++
      skipn (length (reg_editors g)) (reg_editors g')) ->
    In x (reg_rows g) -> SignedRow p x -> auth_key b <> row_key x) ->
  (forall rp, AccOn p pi' g' d l rp <-> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi' g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros V K.
  destruct auth_step as (A1 & A2 & A & Sa & Na), edit_step as (E1 & E2 & E & Se & Ne).
  rewrite A, E, (new_entries _ _ _ _ Sa), (new_entries _ _ _ _ Se) in K.
  exact (rotation_by_entries p pi pi' g g' A1 A2 E1 E2 same_rows A E Sa Se Na Ne V K d l).
Qed.
End Lists.

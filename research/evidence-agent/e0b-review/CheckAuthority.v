(* The rule S7 of ../E0B.md for the two lists of authority and its effect on the force of the
   reports, for every registry and every parameter. Not a result of W9. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec E0bReview.
Import ListNotations.

(* ---------- S7. L1 are the previous entries, L2 the new ones ---------- *)
Definition row_w (x : Row) : Time := match x with RowR w _ | RowE w _ => w end.
Definition row_key (x : Row) : KeyId :=
  match x with RowR _ rp => rc_key (rep_core rp) | RowE _ e => ec_key (ev_core e) end.
Definition After (rows : list Row) (t : Time) : Prop := forall x, In x rows -> row_w x < t.
Definition Kept (rows : list Row) (a b : AuthEntry) : Prop :=
  Holds (auth_reviewer a) (auth_proto a) (auth_key a) b /\
  auth_tl b = auth_tl a /\ auth_from b = auth_from a /\
  (auth_until b = auth_until a \/ (auth_until b < auth_until a /\ After rows (auth_until b))) /\
  (auth_revoked b = auth_revoked a \/ auth_revoked a = None).
Definition Extends (rows : list Row) (L L1 L2 : list AuthEntry) : Prop :=
  Forall2 (Kept rows) L L1 /\ forall b, In b L2 -> After rows (auth_from b).
(* The triple of a new entry is new in its list. *)
Definition triple (a : AuthEntry) := (auth_reviewer a, auth_proto a, auth_key a).
Definition NewTriples (L1 L2 : list AuthEntry) : Prop := NoDup (map triple L2) /\
  forall b, In b L2 -> grants L1 (auth_reviewer b) (auth_proto b) (auth_key b) = [].
(* S7(rows,L,L'). *)
Definition S7 (rows : list Row) (L L' : list AuthEntry) : Prop :=
  exists L1 L2, L' = L1 ++ L2 /\ Extends rows L L1 L2 /\ NewTriples L1 L2.

Lemma holds_b who pr k a :
  (if holds_dec who pr k a then true else false) = true <-> Holds who pr k a.
Proof. destruct (holds_dec who pr k a); split; easy. Qed.

Lemma in_grants L who pr k a : In a (grants L who pr k) <-> In a L /\ Holds who pr k a.
Proof. unfold grants. rewrite filter_In, holds_b. tauto. Qed.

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

Lemma S7_joins rows rows' L L1 L2 M1 M2 : incl rows rows' ->
  Extends rows L L1 L2 -> NewTriples L1 L2 ->
  Extends rows' (L1 ++ L2) M1 M2 -> NewTriples M1 M2 ->
  exists N1 N2, M1 ++ M2 = N1 ++ N2 /\ Extends rows L N1 N2 /\ NewTriples N1 N2.
Proof.
  intros R [F N] [D1 U] [G K] [D2 V].
  assert (forall t, After rows' t -> After rows t) as W by (intros t H x I; apply H, R, I).
  apply Forall2_app_inv_l in G. destruct G as [N1 [N2 [G1 [G2 ->]]]].
  exists N1, (N2 ++ M2). split; [now rewrite app_assoc|]. split; [split|].
  - clear - F G1 W. revert N1 G1. induction F as [|a b L L1 Q _ IH]; intros N1 G1;
      inversion G1 as [|b' c X Y Q' T]; subst; constructor; [|now apply IH].
    destruct Q as [[A1 [A2 A3]] [B [C [D E]]]], Q' as [[A1' [A2' A3']] [B' [C' [D' E']]]].
    split; [repeat split; congruence|]. split; [congruence|]. split; [congruence|]. split.
    + destruct D as [D|[D X]], D' as [D'|[D' X']].
      * left. congruence.
      * right. split; [lia|now apply W].
      * right. rewrite D'. now split.
      * right. split; [lia|now apply W].
    + destruct E as [E|E], E' as [E'|E']; (left; congruence) || (right; congruence).
  - intros c I. apply in_app_or in I. destruct I as [I|I]; [|now apply W, K].
    clear - N G2 I. induction G2 as [|b c' X Y Q _ IH]; [easy|]. destruct I as [->|I].
    + destruct Q as [_ [_ [C _]]]. rewrite C. apply N. now left.
    + apply IH; [|exact I]. intros z J. apply N. now right.
  - assert (forall who pr k, grants L1 who pr k = [] -> grants N1 who pr k = []) as Z.
    { intros who pr k E. pose proof (kept_grants _ _ _ who pr k G1) as H. rewrite E in H.
      now inversion H. }
    split.
    { assert (map triple N2 = map triple L2) as T.
      { clear - G2. induction G2 as [|b c X Y [[E1 [E2 E3]] _] _ IH]; [easy|]. simpl.
        rewrite IH. unfold triple. now rewrite E1, E2, E3. }
      rewrite map_app. apply NoDup_app; [now rewrite T|exact D2|]. intros t I J.
      apply in_map_iff in I. destruct I as [x [<- I]]. apply in_map_iff in J.
      destruct J as [y [E J]]. specialize (V y J). injection E as E1 E2 E3.
      assert (In x (grants (N1 ++ N2) (auth_reviewer y) (auth_proto y) (auth_key y))) as M.
      { apply in_grants. split; [apply in_or_app; now right|]. now repeat split. }
      now rewrite V in M. }
    intros c I. apply in_app_or in I. destruct I as [I|I].
    + clear - U G2 I Z. induction G2 as [|b c' X Y Q _ IH]; [easy|]. destruct I as [->|I].
      * destruct Q as [[-> [-> ->]] _]. apply Z, U. now left.
      * apply IH; [|exact I]. intros z J. apply U. now right.
    + specialize (V c I). unfold grants in V |- *. rewrite filter_app in V.
      now apply app_eq_nil in V.
Qed.

(* A device that skipped revisions may check S7 against the pair it has. *)
Theorem S7_composes rows rows' L L' L'' : incl rows rows' ->
  S7 rows L L' -> S7 rows' L' L'' -> S7 rows L L''.
Proof.
  intros R (L1 & L2 & -> & E & N) (M1 & M2 & -> & E' & N').
  destruct (S7_joins _ _ _ _ _ _ _ R E N E' N') as (N1 & N2 & -> & X). now exists N1, N2.
Qed.
Lemma kept_all rows L : Forall2 (Kept rows) L L.
Proof.
  induction L as [|a L IH]; constructor; [|exact IH]. split; [now repeat split|].
  do 2 (split; [reflexivity|]). split; now left.
Qed.
Lemma S7_stays rows L : S7 rows L L.
Proof.
  exists L, []. split; [symmetry; apply app_nil_r|]. split; [split; [apply kept_all|easy]|].
  split; [constructor|easy].
Qed.

(* An earlier revision is refused: S7 there and back leaves the list as it was. *)
Theorem S7_no_way_back rows rows' L L' : S7 rows L L' -> S7 rows' L' L -> L' = L.
Proof.
  intros (L1 & L2 & -> & [F _] & _) (M1 & M2 & E & [G _] & _). symmetry in E.
  pose proof (Forall2_length F) as H. pose proof (Forall2_length G) as J.
  assert (length M1 + length M2 = length L) as K by (rewrite <- E; symmetry; apply length_app).
  rewrite length_app in J. destruct L2 as [|x L2]; [|simpl in J; lia].
  destruct M2 as [|x M2]; [|simpl in K; lia]. rewrite app_nil_r in *. subst M1.
  clear - F G. induction F as [|a b L L1 Q _ IH]; [reflexivity|].
  inversion G as [|b' a' X Y Q' T]; subst. f_equal; [|now apply IH].
  destruct a, b. unfold Kept, Holds in Q, Q'. simpl in Q, Q'.
  destruct Q as [[-> [-> ->]] [-> [-> [U V]]]], Q' as [_ [_ [_ [U' V']]]].
  f_equal; [lia|]. destruct V, V'; congruence.
Qed.

Section Change.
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

(* A change of authority under S7 never opens a translation: it adds no Accept in force
   and removes no objection in force. *)
Theorem authority_never_opens d l :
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

Theorem trust_until_revoked l :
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

(* Rotation and the end of an authority change nothing: no key is revoked and the key of a
   new entry has signed no row. *)
Hypothesis no_revocation : forall k, RevK pi' g' k -> RevK pi g k.
Hypothesis new_keys : forall b x, In b (A2 ++ E2) -> In x (reg_rows g) -> auth_key b <> row_key x.

Lemma known_back L L1 L2 who pr x l : Extends (reg_rows g) L L1 L2 ->
  incl L2 (A2 ++ E2) -> In x (reg_rows g) ->
  Known (L1 ++ L2) who pr (row_key x) l -> Known L who pr (row_key x) l.
Proof.
  intros [F _] S I [b [J C]]. apply in_grants in J. destruct J as [J H].
  apply in_app_or in J. destruct J as [J|J].
  - apply (kept_covers _ _ _ _ (kept_grants _ _ _ who pr (row_key x) F)).
    exists b. split; [now apply in_grants|exact C].
  - exfalso. destruct H as [_ [_ K]]. exact (new_keys b x (S b J) I K).
Qed.

Theorem rotation_changes_nothing d l :
  (forall rp, AccOn p pi' g' d l rp <-> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi' g' d l rp <-> NegOn p pi g d l rp).
Proof.
  destruct (authority_never_opens d l) as [Acc Neg].
  destruct (trust_until_revoked l) as [TR TE].
  assert (forall w rp, TrustR p pi g w rp l -> ~ RevK pi g (rc_key (rep_core rp))) as VR
    by (intros w rp [_ [a [_ [_ [_ V]]]]]; exact V).
  assert (forall w e rp, TrustE p pi g w e rp l -> ~ RevK pi g (ec_key (ev_core e))) as VE
    by (intros w e rp [_ [L [_ [a [_ [_ [_ V]]]]]]]; exact V).
  assert (forall w e rp, In (RowE w e) (reg_rows g) ->
    KnownE p pi' g' e rp l -> KnownE p pi g e rp l) as Kn.
  { intros w e rp I [S [L [R K]]]. split; [exact S|]. destruct R as [[-> A]| ->].
    - exists (auth pi). split; [now left|]. rewrite auth_is in K.
      now apply (known_back _ _ _ _ _ (RowE w e) l auth_step (incl_appl _ (incl_refl _)) I).
    - exists (reg_editors g). split; [now right|]. rewrite edit_is in K.
      now apply (known_back _ _ _ _ _ (RowE w e) l edit_step (incl_appr _ (incl_refl _)) I). }
  assert (forall w rp, Objection p pi' g' d l w rp -> Objection p pi g d l w rp) as Ob.
  { intros w rp [[I D] [V [S K]]]. rewrite same_rows in I. split; [now split|].
    split; [exact V|]. split; [exact S|]. rewrite auth_is in K.
    now apply (known_back _ _ _ _ _ (RowR w rp) l auth_step (incl_appl _ (incl_refl _)) I). }
  assert (forall rp, AccOn p pi g d l rp -> AccOn p pi' g' d l rp) as Acc'.
  { intros rp [w [[I D] [V [T [N O]]]]]. exists w.
    split; [split; [now rewrite same_rows|exact D]|]. split; [exact V|]. split; [|split].
    - apply TR; [exact I|]. split; [exact T|]. intro R. now apply (VR w rp T), no_revocation.
    - intros [w' [e [[J E] K]]]. rewrite same_rows in J. apply N. exists w', e.
      split; [now split|]. now apply (Kn w').
    - intros [w' [o (J & C & W & V' & [S (a & A & R)] & H)]]. rewrite same_rows in J. apply O. exists w', o.
      do 4 (split; [assumption|]). split; [split; [exact S|]|exact H]. rewrite auth_is in A.
      apply in_app_or in A. destruct A as [A|A].
      + destruct auth_step as [F _]. clear - F A R. induction F as [|x y L L1 K _ IH]; [easy|].
        destruct A as [->|A]; [|destruct (IH A) as (c & I & Q); exists c; split; [now right|exact Q]].
        exists x. destruct K as [[Q1 [_ Q3]] _]. rewrite Q1, Q3 in R. split; [now left|exact R].
      + exfalso. apply (new_keys a (RowR w' o)); [apply in_or_app; now left|exact J|exact (proj2 R)]. }
  split; [intro rp; split; [apply Acc|apply Acc']|]. intro rp. split; [|apply Neg].
  intros [[w O] N]. split; [exists w; now apply Ob|].
  intros [w' [e [[J E] [T C]]]]. apply N. exists w', e.
  split; [split; [now rewrite same_rows|exact E]|]. split.
  - apply TE; [exact J|]. split; [exact T|]. intro R. now apply (VE w' e rp T), no_revocation.
  - destruct C as [C|[rp' [C A]]]; [now left|right]. exists rp'. split; [exact C|now apply Acc'].
Qed.
End Change.

Print Assumptions S7_composes.
Print Assumptions S7_no_way_back.
Print Assumptions authority_never_opens.
Print Assumptions trust_until_revoked.
Print Assumptions rotation_changes_nothing.

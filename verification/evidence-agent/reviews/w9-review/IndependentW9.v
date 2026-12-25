(* Independent W9 definitions review at 19cf40af8a5068e99b129312e231d2513cbd839e. Not a W9 module.
   Every formula of E0B.md (tag e0b-frozen) on data, authority, force, status, S7 and S8 is written
   here a second time from the text, over the constructors and projections only, and compared with
   the definition of the candidate for all values.
   Part 1: authority and force. Part 2: status, FALL, PART. Part 3: S7 and Owned.
   Part 4: signed rows, S8, reachable pairs. Part 5: what the definitions exclude, ONE. *)
From Stdlib Require Import String List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec GenericSpec GenericRefl
  OrderInstances CodecSpec NonVacuitySpec AdmissibleA ReviewSpec AdmissibleB CodecSpecB RegistrySpec
  StatementsB.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* ================= 1. Authority and force ================= *)
Section Text.
Variables (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let p := mkReviewParams claim sig_ok.
Variables (Pi : Policy) (G : Registry).

(* ⟨ ae ∈ L | ae.reviewer = who ∧ ae.proto = pr ∧ ae.key = k ⟩ as the list that keeps the order. *)
Fixpoint tGrant (L : list AuthEntry) (who : ReviewerId) (pr : ProtoId) (k : KeyId) : list AuthEntry :=
  match L with
  | [] => []
  | ae :: r => if ((id_nat (auth_reviewer ae) =? id_nat who) && (id_nat (auth_proto ae) =? id_nat pr) &&
                   (id_nat (auth_key ae) =? id_nat k))%bool
               then ae :: tGrant r who pr k else tGrant r who pr k end.
Definition tKnown L who pr k lang := exists ae, In ae (tGrant L who pr k) /\ m (auth_tl ae) lang.
Definition tRevK (k : KeyId) := exists ae, (In ae (auth Pi) \/ In ae (reg_editors G)) /\
  auth_key ae = k /\ exists x, auth_revoked ae = Some x.
Definition tTrusted L who pr k lang w := exists ae, tGrant L who pr k = [ae] /\ m (auth_tl ae) lang /\
  auth_from ae <= w /\ w < auth_until ae /\ ~ tRevK k.

Lemma id_eqb {tag} (x y : Id tag) : (id_nat x =? id_nat y) = true <-> x = y.
Proof. rewrite Nat.eqb_eq. destruct x, y; cbn. split; congruence. Qed.
Theorem Grant_same L who pr k : grants L who pr k = tGrant L who pr k.
Proof.
  induction L as [|a L IH]; [reflexivity|]. cbn [grants filter tGrant]. fold (grants L who pr k).
  destruct (holds_dec who pr k a) as [(A & B & C)|N].
  - apply id_eqb in A, B, C. rewrite A, B, C, IH. reflexivity.
  - destruct (id_nat (auth_reviewer a) =? id_nat who) eqn:A; [|exact IH].
    destruct (id_nat (auth_proto a) =? id_nat pr) eqn:B; [|exact IH].
    destruct (id_nat (auth_key a) =? id_nat k) eqn:C; [|exact IH].
    apply id_eqb in A, B, C. destruct N. exact (conj A (conj B C)).
Qed.
Theorem Known_same L who pr k lang : Known L who pr k lang <-> tKnown L who pr k lang.
Proof. unfold Known, tKnown. rewrite Grant_same. reflexivity. Qed.
Theorem RevK_same k : RevK Pi G k <-> tRevK k.
Proof.
  unfold RevK, tRevK. split; intros (a & I & K & R); exists a; (split; [|split; [exact K|]]).
  - apply in_app_iff. exact I.
  - destruct (auth_revoked a) as [x|]; [exists x; reflexivity|contradiction R; reflexivity].
  - apply in_app_iff. exact I.
  - destruct R as (x & ->). discriminate.
Qed.
Theorem Trusted_same L who pr k lang w : Trusted Pi G L who pr k lang w <-> tTrusted L who pr k lang w.
Proof.
  unfold Trusted, tTrusted. rewrite Grant_same.
  split; intros (a & E & M & X); exists a; rewrite RevK_same in *; intuition.
Qed.

(* rp = RowR's report with the fields of its core written flat, η likewise. *)
Definition tKnownR rp lang := sig_ok (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) = true /\
  tKnown (auth Pi) (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp)) (rc_key (rep_core rp)) lang.
Definition tTrustR w rp lang := sig_ok (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) = true /\
  tTrusted (auth Pi) (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp)) (rc_key (rep_core rp)) lang w.
Definition tAuthentic rp := sig_ok (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) = true /\
  exists ae, In ae (auth Pi) /\
    (auth_reviewer ae, auth_key ae) = (rc_reviewer (rep_core rp), rc_key (rep_core rp)).
Definition tRight e rp L := (L = auth Pi /\ ec_actor (ev_core e) = rc_reviewer (rep_core rp)) \/
  L = reg_editors G.
Definition tKnownE e rp lang := sig_ok (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e) = true /\
  exists L, tRight e rp L /\
    tKnown L (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) lang.
Definition tTrustE w e rp lang := sig_ok (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e) = true /\
  exists L, tRight e rp L /\
    tTrusted L (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) lang w.
Theorem KnownR_same rp lang : KnownR p Pi rp lang <-> tKnownR rp lang.
Proof. unfold KnownR, tKnownR. cbv zeta. rewrite Known_same. reflexivity. Qed.
Theorem TrustR_same w rp lang : TrustR p Pi G w rp lang <-> tTrustR w rp lang.
Proof. unfold TrustR, tTrustR. cbv zeta. rewrite Trusted_same. reflexivity. Qed.
Theorem Authentic_same rp : Authentic p Pi rp <-> tAuthentic rp.
Proof.
  unfold Authentic, tAuthentic. cbv zeta.
  split; intros (S & a & I & E); (split; [exact S|]); exists a; (split; [exact I|]).
  - destruct E as (-> & ->). reflexivity.
  - injection E as E1 E2. split; assumption.
Qed.
Theorem KnownE_same e rp lang : KnownE p Pi G e rp lang <-> tKnownE e rp lang.
Proof.
  unfold KnownE, tKnownE. cbv zeta. split; intros (S & L & R & K); (split; [exact S|]); exists L;
    (split; [exact R|]); apply Known_same; exact K.
Qed.
Theorem TrustE_same w e rp lang : TrustE p Pi G w e rp lang <-> tTrustE w e rp lang.
Proof.
  unfold TrustE, tTrustE. cbv zeta. split; intros (S & L & R & K); (split; [exact S|]); exists L;
    (split; [exact R|]); apply Trusted_same; exact K.
Qed.

Variables (d : Digest) (lang : Lang).
Definition tListed w rp := In (RowR w rp) (reg_rows G) /\ rc_claim (rep_core rp) = d.
Definition tNamed w e rp := In (RowE w e) (reg_rows G) /\ ec_target (ev_core e) = repid rp.
Definition tObjection w rp := tListed w rp /\ rc_verdict (rep_core rp) <> Accept /\ tKnownR rp lang.
Definition tDisowned w rp := exists w' o, In (RowR w' o) (reg_rows G) /\
  (rc_claim (rep_core o), rc_reviewer (rep_core o)) = (rc_claim (rep_core rp), rc_reviewer (rep_core rp)) /\
  rc_verdict (rep_core o) <> Accept /\ tAuthentic o /\ (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
Definition tAccOn rp := exists w, tListed w rp /\ rc_verdict (rep_core rp) = Accept /\
  rc_tlang (rep_core rp) = lang /\ tTrustR w rp lang /\
  ~ (exists w' e, tNamed w' e rp /\ tKnownE e rp lang) /\ ~ tDisowned w rp.
Definition tAnswered rp := exists w e, tNamed w e rp /\ tTrustE w e rp lang /\
  (ec_act (ev_core e) = Withdraw \/ exists rp', ec_act (ev_core e) = Supersede (repid rp') /\ tAccOn rp').
Definition tNegOn rp := (exists w, tObjection w rp) /\ ~ tAnswered rp.
Definition tOpens x := match x with
  | RowR w rp => rc_claim (rep_core rp) = d /\ rc_verdict (rep_core rp) = Accept /\
      rc_tlang (rep_core rp) = lang /\ tTrustR w rp lang
  | RowE w e => exists w' rp, tObjection w' rp /\ ec_target (ev_core e) = repid rp /\ tTrustE w e rp lang end.
Theorem Objection_same w rp : Objection p Pi G d lang w rp <-> tObjection w rp.
Proof. unfold Objection, tObjection. rewrite KnownR_same. reflexivity. Qed.
Theorem Disowned_same w rp : Disowned p Pi G w rp <-> tDisowned w rp.
Proof.
  unfold Disowned, tDisowned. split.
  - intros (w' & o & I & C & R & V & A & T). exists w', o. rewrite <- Authentic_same, C, R. auto.
  - intros (w' & o & I & E & V & A & T). injection E as C R. exists w', o. rewrite Authentic_same. auto 6.
Qed.
Lemma killed_same rp : (exists w e, Named G w e rp /\ KnownE p Pi G e rp lang) <->
  (exists w e, tNamed w e rp /\ tKnownE e rp lang).
Proof.
  split; intros (w & e & N & K); exists w, e; (split; [exact N|]); apply KnownE_same; exact K.
Qed.
Theorem AccOn_same rp : AccOn p Pi G d lang rp <-> tAccOn rp.
Proof.
  unfold AccOn, tAccOn, Accepts. split; intros (w & X); exists w;
    rewrite ?TrustR_same, ?killed_same, ?Disowned_same in *; tauto.
Qed.
Theorem Answered_same rp : Answered p Pi G d lang rp <-> tAnswered rp.
Proof.
  unfold Answered, tAnswered. split; intros (w & e & N & T & A); exists w, e; (split; [exact N|]);
    (split; [apply TrustE_same; exact T|]); (destruct A as [A|(r & S & A)]; [left; exact A|]);
    right; exists r; (split; [exact S|]); apply AccOn_same; exact A.
Qed.
Theorem NegOn_same rp : NegOn p Pi G d lang rp <-> tNegOn rp.
Proof.
  unfold NegOn, tNegOn. rewrite Answered_same. split; intros ((w & O) & N); (split; [|exact N]);
    exists w; apply Objection_same; exact O.
Qed.
Theorem Opens_same x : Opens p Pi G d lang x <-> tOpens x.
Proof.
  destruct x as [w rp|w e]; cbn [Opens tOpens].
  - unfold Accepts. rewrite TrustR_same. tauto.
  - split; intros (w' & rp & O & N & T); exists w', rp;
      (split; [apply Objection_same; exact O|split; [exact N|apply TrustE_same; exact T]]).
Qed.

End Text.

(* ================= 2. Status ================= *)
Section Status.
Variables (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let p := mkReviewParams claim sig_ok.
Variables (Pi : Policy) (Rv : option Registry) (cc : CC) (t : Time).
Definition tHas g := Rv = Some g /\ reg_ppid g = policy_id Pi.
Definition tNeg g := tNegOn sig_ok Pi g (claim cc) (cc_tlang cc).
Definition tValid g rp := tAccOn sig_ok Pi g (claim cc) (cc_tlang cc) rp /\ t < rc_exp (rep_core rp).
Definition tVSet g (pr : ProtoId) (id : ReportId) :=
  exists rp, tValid g rp /\ rc_proto (rep_core rp) = pr /\ repid rp = id.
(* StrictlySorted by index and the order of §1.4 on pairs. *)
Definition tLess (x y : ProtoId * ReportId) := let '(mkId a, mkId b) := x in let '(mkId c, mkId d) := y in
  a < c \/ (a = c /\ b < d).
Definition tCanon V (P : ProtoId -> ReportId -> Prop) :=
  (forall i x y, nth_error V i = Some x -> nth_error V (S i) = Some y -> tLess x y) /\
  forall pr id, In (pr, id) V <-> P pr id.
Definition tStatus (s : Outcome) := match s with
  | Withheld review_unavailable => forall g, ~ tHas g
  | Withheld review_negative => exists g, tHas g /\ exists rp, tNeg g rp
  | Admitted_as (Reviewed V) => exists g, tHas g /\ (forall rp, ~ tNeg g rp) /\ V <> [] /\ tCanon V (tVSet g)
  | Admitted_as Unreviewed_b => exists g, tHas g /\ (forall rp, ~ tNeg g rp) /\ forall rp, ~ tValid g rp end.
Lemma Neg_same g rp : Neg p Pi cc g rp <-> tNeg g rp.
Proof. unfold Neg, tNeg. apply NegOn_same. Qed.
Lemma ValidAcc_same g rp : ValidAcc p Pi cc t g rp <-> tValid g rp.
Proof. unfold ValidAcc, tValid. rewrite <- (AccOn_same claim). reflexivity. Qed.
Lemma VSet_same g pr id : VSet p Pi cc t g (pr, id) <-> tVSet g pr id.
Proof.
  unfold VSet, tVSet. split.
  - intros (rp & V & E). injection E as -> ->. exists rp. rewrite <- ValidAcc_same. auto.
  - intros (rp & V & <- & <-). exists rp. rewrite ValidAcc_same. auto.
Qed.
Lemma PairLt_same x y : PairLt x y <-> tLess x y.
Proof.
  destruct x as [[a] [b]], y as [[c] [e]]. unfold PairLt; cbn.
  split; (intros [H|[H K]]; [left; exact H|right; split; [congruence|exact K]]).
Qed.
Lemma Canon_same V g : CanonSet PairLt V (VSet p Pi cc t g) <-> tCanon V (tVSet g).
Proof.
  unfold CanonSet, tCanon. rewrite StrictlySorted_index. split.
  - intros (S & M). split.
    + intros i x y X Y. apply PairLt_same. exact (S i x y X Y).
    + intros pr id. rewrite M. apply VSet_same.
  - intros (S & M). split.
    + intros i x y X Y. apply PairLt_same. exact (S i x y X Y).
    + intros [pr id]. rewrite M. symmetry. apply VSet_same.
Qed.
Lemma none_same {A} (P Q : A -> Prop) : (forall x, P x <-> Q x) -> (~ (exists x, P x) <-> forall x, ~ Q x).
Proof.
  intro E. split; [intros N x H; apply N; exists x; apply E; exact H|].
  intros N (x & H). exact (N x (proj1 (E x) H)).
Qed.
Theorem Status_same s : Status p Pi Rv cc t s <-> tStatus s.
Proof.
  destruct s as [[|]|[|V]]; cbn [Status tStatus].
  - apply none_same. intro g. reflexivity.
  - split; intros (g & H & rp & N); exists g; (split; [exact H|]); exists rp; apply Neg_same; exact N.
  - split; intros (g & H & N & A); exists g; (split; [exact H|]);
      rewrite (none_same _ _ (Neg_same g)), (none_same _ _ (ValidAcc_same g)) in *; auto.
  - split; intros (g & H & N & E & C); exists g; (split; [exact H|]);
      rewrite (none_same _ _ (Neg_same g)), Canon_same in *; auto.
Qed.

(* Ends and min({cap} ∪ Ends): the least element of the set, without the bound t. *)
Definition tEnds b := exists g rp, tHas g /\ tValid g rp /\ b = rc_exp (rep_core rp).
Definition tMin (S : Time -> Prop) v := S v /\ forall b, S b -> v <= b.
Theorem EndOK_same cap v : EndOK p Pi Rv cc t cap v <-> tMin (fun b => b = cap \/ tEnds b) v.
Proof.
  assert (E : forall b, Ends p Pi Rv cc t b <-> tEnds b).
  { intro b. split; intros (g & rp & H & V & X); exists g, rp;
      (split; [exact H|split; [apply ValidAcc_same; exact V|exact X]]). }
  assert (L : forall b, tEnds b -> t < b) by (intros b (g & rp & _ & (_ & V) & ->); exact V).
  unfold EndOK, MinOK, tMin. split.
  - intros (C & A & X). split.
    + destruct X as [X|(X & _)]; [left; exact X|right; apply E; exact X].
    + intros b [->|B]; [exact C|]. apply A; [apply E; exact B|exact (L b B)].
  - intros (X & A). split; [apply A; left; reflexivity|]. split.
    + intros b B _. apply A. right. apply E. exact B.
    + destruct X as [X|X]; [left; exact X|]. right. split; [apply E; exact X|exact (L v X)].
Qed.

(* ONE, its half without an algorithm: at most one decision. *)
Lemma Has_one g g' : Has Pi Rv g -> Has Pi Rv g' -> g' = g.
Proof. intros (A & _) (B & _). congruence. Qed.
Lemma none_and_some g V : ~ (exists rp, ValidAcc p Pi cc t g rp) -> V <> [] ->
  CanonSet PairLt V (VSet p Pi cc t g) -> False.
Proof.
  intros N E (_ & M). destruct V as [|x V]; [exact (E eq_refl)|].
  destruct (proj1 (M x) (or_introl eq_refl)) as (rp & X & _). apply N. exists rp. exact X.
Qed.
Lemma PairLt_order : (forall x, ~ PairLt x x) /\ forall x y z, PairLt x y -> PairLt y z -> PairLt x z.
Proof.
  split.
  - intros [[x] [y]]. unfold PairLt; cbn. lia.
  - intros [[x] [y]] [[x1] [y1]] [[x2] [y2]]. unfold PairLt; cbn. intros [P|[P P']] [Q|[Q Q']];
      try injection P as ->; try injection Q as ->; solve [left; lia|right; split; [reflexivity|lia]].
Qed.
Theorem Status_one a b : Status p Pi Rv cc t a -> Status p Pi Rv cc t b -> a = b.
Proof.
  destruct a as [[|]|[|V]], b as [[|]|[|W]]; cbn [Status]; intros A B; try reflexivity;
    try (destruct A as (g & H & A)); try (destruct B as (g' & H' & B));
    try solve [exfalso; match goal with N : ~ exists g, Has _ _ g |- _ => apply N; eexists; eassumption end];
    pose proof (Has_one _ _ H H'); subst g';
    try solve [exfalso; destruct A as (A1 & A2); destruct B as (B1 & B2); auto];
    try solve [exfalso; destruct B as (B1 & B2); auto]; try solve [exfalso; destruct A as (A1 & A2); auto].
  - exfalso. destruct A as (_ & N), B as (_ & E & X). exact (none_and_some g W N E X).
  - exfalso. destruct B as (_ & N), A as (_ & E & X). exact (none_and_some g V N E X).
  - destruct A as (_ & _ & X), B as (_ & _ & Y). do 2 f_equal.
    exact (LG_2 PairLt (proj1 PairLt_order) (proj2 PairLt_order) V W _ X Y).
Qed.

(* HELD: the condition of the consequence of T4_b is the set VSet. *)
Theorem Stands_same g rp : (exists w, Stands p Pi cc t g w rp) <-> ValidAcc p Pi cc t g rp.
Proof.
  unfold ValidAcc, AccOn, Stands, Accepts. cbv zeta. split.
  - intros (w & L & V & T & R & X & K & A). split; [|exact X]. exists w. split; [exact L|].
    split; [exact (conj V T)|]. split; [exact R|]. split; [exact K|].
    intros (w' & o & I & C & P & N & S & O). destruct L as (_ & L).
    destruct (A w' o (conj I (eq_trans C L)) N S P) as (B1 & B2). lia.
  - intros ((w & L & (V & T) & R & K & D) & X). exists w. repeat (split; [assumption|]).
    intros w' o (I & C) N S P. destruct L as (_ & L).
    destruct (le_lt_dec w w') as [B|B].
    { destruct D. exists w', o. repeat (split; [assumption||congruence|]). left. exact B. }
    destruct (le_lt_dec (rc_iss (rep_core rp)) (rc_iss (rep_core o))) as [B'|B']; [|split; assumption].
    destruct D. exists w', o. repeat (split; [assumption||congruence|]). right. exact B'.
Qed.
Theorem Held_same g V : Has Pi Rv g -> (forall rp, ~ Neg p Pi cc g rp) -> StrictlySorted PairLt V ->
  (Held p Pi cc t g V <-> Status p Pi Rv cc t (Admitted_as (Reviewed V))).
Proof.
  intros H N S. unfold Held. cbn [Status].
  assert (M : forall pr id, (exists w rp, rc_proto (rep_core rp) = pr /\ repid rp = id /\ Stands p Pi cc t g w rp) <->
    VSet p Pi cc t g (pr, id)).
  { intros pr id. unfold VSet. split.
    - intros (w & rp & <- & <- & X). exists rp. split; [|reflexivity]. apply Stands_same. exists w. exact X.
    - intros (rp & X & E). injection E as -> ->. apply Stands_same in X. destruct X as (w & X). exists w, rp. auto. }
  split.
  - intros (E & A). exists g. split; [exact H|]. split; [intros (rp & X); exact (N rp X)|]. split; [exact E|].
    split; [exact S|]. intros [pr id]. rewrite A. apply M.
  - intros (g' & (H' & _) & _ & E & _ & A). destruct H as (H & _). assert (g' = g) by congruence. subst g'.
    split; [exact E|]. intros pr id. rewrite M. apply A.
Qed.
End Status.

(* FALL: s' is not above s. *)
Definition tBelow (s' s : Outcome) := (exists w, s' = Withheld w) \/
  (s' = Admitted_as Unreviewed_b /\ ~ exists w, s = Withheld w) \/
  (exists V' V, s' = Admitted_as (Reviewed V') /\ s = Admitted_as (Reviewed V) /\ forall x, In x V' -> In x V).
Theorem Below_same s' s : Below s' s <-> tBelow s' s.
Proof.
  unfold tBelow. split.
  - destruct s' as [w|[|V']].
    + intros _. left. exists w. reflexivity.
    + destruct s as [w|st]; cbn [Below]; [contradiction|]. intros _. right; left.
      split; [reflexivity|intros (x & E); discriminate E].
    + destruct s as [w|[|V]]; cbn [Below]; try contradiction. intro H. right; right. exists V', V. auto.
  - intros [(w & ->)|[(-> & N)|(V' & V & -> & -> & I)]]; cbn [Below]; [exact I| |exact I].
    destruct s as [w|st]; [apply N; exists w; reflexivity|exact I].
Qed.
(* PART. *)
Definition tPart g g' d := reg_ppid g' = reg_ppid g /\ reg_editors g' = reg_editors g /\ incl (reg_rows g') (reg_rows g) /\
  (forall w rp, In (RowR w rp) (reg_rows g) -> rc_claim (rep_core rp) = d -> In (RowR w rp) (reg_rows g')) /\
  (forall w e w' rp, In (RowE w e) (reg_rows g) -> In (RowR w' rp) (reg_rows g) -> rc_claim (rep_core rp) = d ->
     ec_target (ev_core e) = repid rp -> In (RowE w e) (reg_rows g')).
Theorem Part_same g g' d : Part g g' d <-> tPart g g' d.
Proof.
  unfold Part, tPart. split; intros (P & E & I & R); repeat (split; [assumption|]).
  - split; [intros w rp X C; exact (R _ X C)|].
    intros w e w' rp X Y C T. apply (R _ X). exists w', rp. auto.
  - destruct R as (R1 & R2). intros [w rp|w e] X C; cbn [Concerns] in C; [exact (R1 _ _ X C)|].
    destruct C as (w' & rp & Y & C & T). exact (R2 _ _ _ _ X Y C T).
Qed.

(* ================= 3. S7 and Owned ================= *)
Definition tAfter (rows : list RegRow) b := forall x, In x rows -> row_w x < b.
Definition tS7 rows L L' := exists L1 L2, L' = L1 ++ L2 /\ length L1 = length L /\
  (forall i a b, nth_error L i = Some a -> nth_error L1 i = Some b ->
     (auth_reviewer b, auth_key b, auth_proto b, auth_tl b, auth_from b) =
       (auth_reviewer a, auth_key a, auth_proto a, auth_tl a, auth_from a) /\
     (auth_until b = auth_until a \/ (auth_until b < auth_until a /\ tAfter rows (auth_until b))) /\
     (auth_revoked b = auth_revoked a \/ auth_revoked a = None)) /\
  (forall ae, In ae L2 -> tAfter rows (auth_from ae) /\
     tGrant L1 (auth_reviewer ae) (auth_proto ae) (auth_key ae) = []) /\
  (forall i j a b, nth_error L2 i = Some a -> nth_error L2 j = Some b -> i <> j ->
     (auth_reviewer a, auth_proto a, auth_key a) <> (auth_reviewer b, auth_proto b, auth_key b)).
Lemma Forall2_index {A B} (P : A -> B -> Prop) : forall l l', Forall2 P l l' <-> length l' = length l /\
  forall i a b, nth_error l i = Some a -> nth_error l' i = Some b -> P a b.
Proof.
  induction l as [|x l IH]; intros [|y l']; split.
  - intros _. split; [reflexivity|]. intros [|i] a b E; discriminate E.
  - intros _. constructor.
  - intro F. inversion F.
  - intros (E & _). discriminate E.
  - intro F. inversion F.
  - intros (E & _). discriminate E.
  - intro F. inversion F as [|? ? ? ? H H']; subst. apply IH in H'. destruct H' as (E & N).
    split; [cbn; congruence|]. intros [|i] a b X Y; cbn in X, Y; [congruence|exact (N i a b X Y)].
  - intros (E & N). constructor; [exact (N 0 x y eq_refl eq_refl)|]. apply IH. split; [cbn in E; congruence|].
    intros i a b X Y. exact (N (S i) a b X Y).
Qed.
Lemma NoDup_index {A B} (f : A -> B) : forall l, NoDup (map f l) <->
  forall i j a b, nth_error l i = Some a -> nth_error l j = Some b -> i <> j -> f a <> f b.
Proof.
  intro l. rewrite NoDup_nth_error, length_map. split.
  - intros N i j a b X Y D E. apply D. apply N; [apply nth_error_Some; congruence|].
    rewrite !nth_error_map, X, Y. cbn. congruence.
  - intros N i j I E. destruct (Nat.eq_dec i j) as [H|H]; [exact H|]. exfalso.
    rewrite !nth_error_map in E. destruct (nth_error l i) as [a|] eqn:X; [|apply nth_error_None in X; lia].
    destruct (nth_error l j) as [b|] eqn:Y; [|discriminate E]. cbn in E. injection E as E. exact (N i j a b X Y H E).
Qed.
Theorem S7_same rows L L' : S7 rows L L' <-> tS7 rows L L'.
Proof.
  unfold S7, tS7, Extends, NewTriples. split.
  - intros (L1 & L2 & E & (F & A) & D & N). exists L1, L2. split; [exact E|]. apply Forall2_index in F.
    destruct F as (LN & F). split; [exact LN|]. split; [|split].
    + intros i a b X Y. destruct (F i a b X Y) as ((R & P & K) & T & FR & U & RV).
      split; [congruence|]. exact (conj U RV).
    + intros ae I. split; [exact (A ae I)|]. rewrite <- Grant_same. exact (N ae I).
    + apply (NoDup_index auth_triple). exact D.
  - intros (L1 & L2 & E & LN & F & A & D). exists L1, L2. split; [exact E|]. split; split.
    + apply Forall2_index. split; [exact LN|]. intros i a b X Y. destruct (F i a b X Y) as (Q & U & RV).
      injection Q as Q1 Q2 Q3 Q4 Q5. unfold Kept, Holds. auto 8.
    + intros ae I. exact (proj1 (A ae I)).
    + apply (NoDup_index auth_triple). exact D.
    + intros ae I. rewrite Grant_same. exact (proj2 (A ae I)).
Qed.

(* ================= 4. Signed rows, S8, reachable pairs ================= *)
Section Rows.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat).
Variables (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let p := mkReviewParams claim sig_ok.
(* digest(idris:e0b:report, core) from the bytes. *)
Definition tAddress (c : ReportCore) : ReportId :=
  mkId (be_value (Hash (enc fBytes (ascii_bytes "idris:e0b:report"%string) ++ be 8 n ++ enc (fReportCore s) c))).
Theorem address_same c : report_id s Hash n c = tAddress c.
Proof. reflexivity. Qed.
Definition tSigned rp := Enc (fReport s) rp /\ repid rp = tAddress (rep_core rp) /\
  sig_ok (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) = true.
Definition tSignedE e := Enc (fEvent s) e /\ sig_ok (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e) = true.
Definition tAcc cc t a := tSigned a /\ rc_claim (rep_core a) = claim cc /\ rc_tlang (rep_core a) = cc_tlang cc /\
  rc_verdict (rep_core a) = Accept /\ rc_iss (rep_core a) <= t /\ t < rc_exp (rep_core a).
Theorem SignedR_same rp : SignedR s Hash n p rp <-> tSigned rp.
Proof. reflexivity. Qed.
Theorem SignedE_same e : SignedE s p e <-> tSignedE e.
Proof. reflexivity. Qed.
Theorem Acc_same cc t a : SignedAccept s Hash n p cc t a <-> tAcc cc t a.
Proof.
  unfold SignedAccept, tAcc, Accepts. cbv zeta. change (SignedR s Hash n p a) with (tSigned a).
  cbn [rv_claim p]. tauto.
Qed.
Definition tcc0 := mkCC (mkId 10) 0 1 [16 * 98 + 8] (mkId 2) [mkSeg 0 1 [98]] (mkId 3) (mkId 4) None.
Theorem NV_SIG_b_same : NV_SIG_b s Hash n p <-> exists a, tAcc tcc0 1 a.
Proof. unfold NV_SIG_b. change cc0 with tcc0. split; intros (a & A); exists a; apply Acc_same; exact A. Qed.

Variables (Pi : Policy) (G : Registry).
Definition tbody x := match x with RowR _ rp => BodyR (rep_core rp) | RowE _ e => BodyE (ev_core e) end.
Definition tFollows y x := row_w y <= row_w x /\ tbody y <> tbody x.
Definition tFormed w rp := repid rp = tAddress (rep_core rp) /\
  (rc_verdict (rep_core rp) = Accept -> rc_iss (rep_core rp) <= w /\ w < rc_exp (rep_core rp)).
Definition tRefers w e rp := (exists w0, In (RowR w0 rp) (reg_rows G)) /\ repid rp = ec_target (ev_core e) /\
  match ec_act (ev_core e) with Withdraw => True | Supersede new =>
    new <> ec_target (ev_core e) /\ exists w1 rp1, In (RowR w1 rp1) (reg_rows G) /\ repid rp1 = new /\
      rc_claim (rep_core rp1) = rc_claim (rep_core rp) /\
      (rc_verdict (rep_core rp1) = Accept -> w < rc_exp (rep_core rp1)) end.
Definition tJoins x := (forall y, In y (reg_rows G) -> tFollows y x) /\ match x with
  | RowR w rp => tFormed w rp /\ tTrustR sig_ok Pi G w rp (rc_tlang (rep_core rp)) /\
      (rc_verdict (rep_core rp) = Accept -> ~ tDisowned sig_ok Pi G w rp)
  | RowE w e => exists rp, tRefers w e rp /\ tTrustE sig_ok Pi G w e rp (rc_tlang (rep_core rp)) end.
Lemma Refers_same w e rp : Refers G w e rp <-> tRefers w e rp.
Proof.
  unfold Refers, tRefers. cbv zeta. destruct (ec_act (ev_core e)) as [|new].
  - split; intros (A & B & C); repeat (split; [assumption|]); [exact I|intros new E; discriminate E].
  - split; intros (A & B & C); repeat (split; [assumption|]); [exact (C new eq_refl)|].
    intros new' E. injection E as <-. exact C.
Qed.
Theorem Joins_same x : Joins s Hash n p Pi G x <-> tJoins x.
Proof.
  unfold Joins, tJoins, p. destruct x as [w rp|w e].
  - rewrite TrustR_same, Disowned_same. reflexivity.
  - split; intros (F & rp & R & T); (split; [exact F|]); exists rp;
      (split; [apply Refers_same; exact R|apply (TrustE_same claim); exact T]).
Qed.
Definition tRowOk x := match x with
  | RowR w rp => tFormed w rp /\ tKnownR sig_ok Pi rp (rc_tlang (rep_core rp))
  | RowE w e => exists rp, tRefers w e rp /\ tKnownE sig_ok Pi G e rp (rc_tlang (rep_core rp)) end.
Theorem RowOk_same x : RowOk s Hash n p Pi G x <-> tRowOk x.
Proof.
  unfold p. destruct x as [w rp|w e]; cbn [RowOk tRowOk].
  - rewrite KnownR_same. reflexivity.
  - split; intros (rp & R & T); exists rp; (split; [apply Refers_same; exact R|apply (KnownE_same claim); exact T]).
Qed.
Definition tFits now := reg_ppid G = policy_id Pi /\
  (forall a b, (In a (auth Pi) \/ In a (reg_editors G)) -> (In b (auth Pi) \/ In b (reg_editors G)) ->
     auth_key a = auth_key b -> auth_reviewer a = auth_reviewer b) /\
  (forall i j x y, i < j -> nth_error (reg_rows G) i = Some x -> nth_error (reg_rows G) j = Some y -> tFollows x y) /\
  forall x, In x (reg_rows G) -> tRowOk x /\ row_w x <= now.
Lemma pairs_index {A} (R : A -> A -> Prop) : forall l, ForallOrdPairs R l <->
  forall i j x y, i < j -> nth_error l i = Some x -> nth_error l j = Some y -> R x y.
Proof.
  induction l as [|a l IH]; split.
  - intros _ [|i] j x y _ X; discriminate X.
  - intros _. constructor.
  - intro F. inversion F as [|? ? H H']; subst. intros [|i] [|j] x y L X Y; try lia; cbn in X, Y.
    + injection X as <-. rewrite Forall_forall in H. exact (H y (nth_error_In _ _ Y)).
    + apply (proj1 IH H' i j x y); [lia|exact X|exact Y].
  - intro N. constructor.
    + apply Forall_forall. intros y I. apply In_nth_error in I. destruct I as (j & Y).
      exact (N 0 (S j) a y (Nat.lt_0_succ j) eq_refl Y).
    + apply IH. intros i j x y L X Y. exact (N (S i) (S j) x y (proj1 (Nat.succ_lt_mono i j) L) X Y).
Qed.
Theorem Fits_same now : PairFits s Hash n p now Pi G <-> tFits now.
Proof.
  unfold PairFits, tFits, Owned, By. rewrite pairs_index. split.
  - intros (P & O & F & R & B). split; [exact P|]. split; [|split; [exact F|]].
    + intros a b I J. apply O; apply in_app_iff; assumption.
    + intros x X. split; [apply RowOk_same; exact (R x X)|exact (B x X)].
  - intros (P & O & F & R). split; [exact P|]. split; [|split; [exact F|split]].
    + intros a b I J. apply O; apply in_app_iff; assumption.
    + intros x X. apply RowOk_same. exact (proj1 (R x X)).
    + intros x X. exact (proj2 (R x X)).
Qed.
End Rows.

(* Reachable pairs. A change of the text is an admitted row or new lists; pid = ppid holds after each.
   The premise of a_row (decision 6) is exactly this condition for a row. *)
Section Steps.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).
Definition tChange (Pi : Policy) (G : Registry) (Pi' : Policy) (G' : Registry) : Prop :=
  reg_ppid G' = policy_id Pi' /\
  ((exists x, Joins s Hash n p Pi G x /\ Pi' = Pi /\ G' = mkRegistry (reg_ppid G) (reg_editors G) (reg_rows G ++ [x])) \/
   (reg_rows G' = reg_rows G /\ Owned Pi' G' /\ tS7 (reg_rows G) (auth Pi) (auth Pi') /\
    tS7 (reg_rows G) (reg_editors G) (reg_editors G'))).
Theorem Step_same Pi G Pi' G' : Step s Hash n p Pi G Pi' G' <-> tChange Pi G Pi' G'.
Proof.
  split.
  - intros [pi g x P J|pi g pi' g' P O R A E].
    + split; [exact P|]. left. exists x. auto.
    + split; [exact P|]. right. rewrite <- !S7_same. auto.
  - intros (P & [(x & J & -> & ->)|(R & O & A & E)]).
    + apply a_row; [exact P|exact J].
    + apply the_lists; [exact P|exact O|exact R|apply S7_same; exact A|apply S7_same; exact E].
Qed.
Inductive tReach : nat -> Policy -> Registry -> Policy -> Registry -> Prop :=
| tr0 Pi G : tReach 0 Pi G Pi G
| trS k Pi G P1 G1 P2 G2 : tChange Pi G P1 G1 -> tReach k P1 G1 P2 G2 -> tReach (S k) Pi G P2 G2.
Lemma tReach_snoc k : forall Pi G P1 G1 P2 G2, tReach k Pi G P1 G1 -> tChange P1 G1 P2 G2 -> tReach (S k) Pi G P2 G2.
Proof.
  induction k as [|k IH]; intros Pi G P1 G1 P2 G2 R C; inversion R; subst.
  - exact (trS _ _ _ _ _ _ _ C (tr0 _ _)).
  - eapply trS; [eassumption|]. eapply IH; eassumption.
Qed.
Lemma Reachable_front Pi G P1 G1 P2 G2 : Step s Hash n p Pi G P1 G1 -> Reachable s Hash n p P1 G1 P2 G2 ->
  Reachable s Hash n p Pi G P2 G2.
Proof.
  intros A R. induction R as [|P2 G2 P3 G3 R IH B]; [exact (one_more _ _ _ _ _ _ _ _ _ _ (the_same _ _ _ _ _ _) A)|].
  exact (one_more _ _ _ _ _ _ _ _ _ _ IH B).
Qed.
Theorem Reachable_same Pi G Pi' G' : Reachable s Hash n p Pi G Pi' G' <-> exists k, tReach k Pi G Pi' G'.
Proof.
  split.
  - intro R. induction R as [|P1 G1 P2 G2 R (k & IH) A]; [exists 0; constructor|].
    exists (S k). apply Step_same in A. exact (tReach_snoc k _ _ _ _ _ _ IH A).
  - intros (k & R). induction R as [|k Pi G P1 G1 P2 G2 C R IH]; [constructor|].
    apply Step_same in C. exact (Reachable_front _ _ _ _ _ _ C IH).
Qed.
End Steps.

(* ================= 5. What the definitions exclude ================= *)
(* A translation is admissible only at ST. *)
Theorem no_translation_elsewhere gp pb e rv pay items i s tr :
  AdmT_b gp pb e rv pay items i s tr -> exists id qr, s = ST id qr.
Proof. destruct s; cbn [AdmT_b]; try contradiction. eauto. Qed.

(* ---------- Assumptions ---------- *)
Print Assumptions Grant_same.
Print Assumptions Known_same.
Print Assumptions RevK_same.
Print Assumptions Trusted_same.
Print Assumptions KnownR_same.
Print Assumptions TrustR_same.
Print Assumptions Authentic_same.
Print Assumptions KnownE_same.
Print Assumptions TrustE_same.
Print Assumptions Objection_same.
Print Assumptions Disowned_same.
Print Assumptions AccOn_same.
Print Assumptions Answered_same.
Print Assumptions NegOn_same.
Print Assumptions Opens_same.
Print Assumptions Status_same.
Print Assumptions EndOK_same.
Print Assumptions Status_one.
Print Assumptions Stands_same.
Print Assumptions Held_same.
Print Assumptions Below_same.
Print Assumptions Part_same.
Print Assumptions S7_same.
Print Assumptions address_same.
Print Assumptions SignedR_same.
Print Assumptions SignedE_same.
Print Assumptions Acc_same.
Print Assumptions NV_SIG_b_same.
Print Assumptions Joins_same.
Print Assumptions RowOk_same.
Print Assumptions Fits_same.
Print Assumptions Step_same.
Print Assumptions Reachable_same.
Print Assumptions no_translation_elsewhere.

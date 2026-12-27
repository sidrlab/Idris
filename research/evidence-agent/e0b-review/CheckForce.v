(* The binding of a report to a translation and the effect of a row on the force of the reports,
   for every registry and every parameter. Not a result of W9. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg PolicyRefl W2Types InputSpec
  ManifestAlg ManifestRefl PepSpec AdmissibleA E0bReview.
Import ListNotations.

(* ---------- The claim ---------- *)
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

(* ---------- The force is computable ---------- *)
Definition knownb L who pr k l := existsb (fun a => mb (auth_tl a) l) (grants L who pr k).
Definition revkb pi g k := existsb (fun a => id_eqb (auth_key a) k &&
  match auth_revoked a with Some _ => true | None => false end) (auth pi ++ reg_editors g).
Definition trustedb pi g L who pr k l w := match grants L who pr k with
  | [a] => mb (auth_tl a) l && ((auth_from a <=? w) && (w <? auth_until a) && negb (revkb pi g k))
  | _ => false end.

Lemma knownb_ref L who pr k l : knownb L who pr k l = true <-> Known L who pr k l.
Proof.
  unfold knownb, Known. rewrite existsb_exists. split; intros [a [I C]]; exists a;
    (split; [exact I|now apply mb_ref]).
Qed.
Lemma revkb_ref pi g k : revkb pi g k = true <-> RevK pi g k.
Proof.
  unfold revkb, RevK. rewrite existsb_exists. split; intros [a [I C]]; exists a;
    (split; [exact I|]).
  - apply andb_true_iff in C. destruct C as [C D]. split; [now apply id_eqb_spec|].
    now destruct (auth_revoked a).
  - destruct C as [C D]. apply andb_true_iff. split; [now apply id_eqb_spec|].
    now destruct (auth_revoked a).
Qed.
Lemma trustedb_ref pi g L who pr k l w :
  trustedb pi g L who pr k l w = true <-> Trusted pi g L who pr k l w.
Proof.
  unfold trustedb, Trusted. destruct (grants L who pr k) as [|a [|b r]].
  - split; [easy|]. intros [x [E _]]. easy.
  - rewrite !andb_true_iff, negb_true_iff, Nat.leb_le, Nat.ltb_lt.
    rewrite (mb_ref _ (auth_tl a) l). split.
    + intros [C [W V]]. exists a. repeat split; try easy.
      intro R. apply revkb_ref in R. congruence.
    + intros [x [E [C [W V]]]]. injection E as <-. repeat split; try easy.
      destruct (revkb pi g k) eqn:R; [|easy]. exfalso. now apply V, revkb_ref.
  - split; [easy|]. intros [x [E _]]. easy.
Qed.

Section Force.
Variables (p : ReviewParams) (pi : Policy) (g : Registry) (d : Digest) (l : Lang).

Definition sigR rp := rv_sig_ok p (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp).
Definition sigE e := rv_sig_ok p (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e).
Definition by_list (f : list AuthEntry -> bool) (e : Event) (rp : Report) : bool :=
  (id_eqb (ec_actor (ev_core e)) (rc_reviewer (rep_core rp)) && f (auth pi)) || f (reg_editors g).
Definition closesb (rp : Report) (x : Row) : bool := match x with
  | RowE _ e => id_eqb (ec_target (ev_core e)) (repid rp) && (sigE e && by_list (fun L =>
      knownb L (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) l) e rp)
  | _ => false end.
Definition acceptb (v : Verdict) := match v with Accept => true | _ => false end.
Definition about (rp : Report) := id_eqb (rc_claim (rep_core rp)) d.
Definition objectsb (rp : Report) : bool := about rp &&
  (negb (acceptb (rc_verdict (rep_core rp))) && (sigR rp && knownb (auth pi)
     (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp)) (rc_key (rep_core rp)) l)).
Definition authenticb (rp : Report) : bool := sigR rp && existsb (fun a =>
  id_eqb (auth_reviewer a) (rc_reviewer (rep_core rp)) && id_eqb (auth_key a) (rc_key (rep_core rp))) (auth pi).
(* By the row x the author of the Accept rp admitted at w has left it. *)
Definition leavesb (w : Time) (rp : Report) (x : Row) : bool := match x with
  | RowR w' o => id_eqb (rc_claim (rep_core o)) (rc_claim (rep_core rp)) &&
      (id_eqb (rc_reviewer (rep_core o)) (rc_reviewer (rep_core rp)) &&
       (negb (acceptb (rc_verdict (rep_core o))) && (authenticb o &&
        ((w <=? w') || (rc_iss (rep_core rp) <=? rc_iss (rep_core o))))))
  | _ => false end.
Definition acceptsb (rp : Report) : bool :=
  acceptb (rc_verdict (rep_core rp)) && id_eqb (rc_tlang (rep_core rp)) l.
Definition holdsb (w : Time) (rp : Report) : bool := about rp &&
  (acceptsb rp && (sigR rp &&
     (trustedb pi g (auth pi) (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp))
        (rc_key (rep_core rp)) l w &&
      (negb (existsb (closesb rp) (reg_rows g)) && negb (existsb (leavesb w rp) (reg_rows g)))))).
Definition reports (f : Time -> Report -> bool) : list Report := flat_map (fun x => match x with
  | RowR w rp => if f w rp then [rp] else [] | _ => [] end) (reg_rows g).
Definition accs : list Report := reports holdsb.
Definition answersb (rp : Report) (x : Row) : bool := match x with
  | RowE w e => id_eqb (ec_target (ev_core e)) (repid rp) && (sigE e && (by_list (fun L =>
      trustedb pi g L (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) l w) e rp &&
      match ec_act (ev_core e) with
      | Withdraw => true | Supersede n => existsb (fun a => id_eqb n (repid a)) accs end))
  | _ => false end.
Definition negs : list Report :=
  reports (fun _ rp => objectsb rp && negb (existsb (answersb rp) (reg_rows g))).

Lemma reports_in f rp : In rp (reports f) <->
  exists w, In (RowR w rp) (reg_rows g) /\ f w rp = true.
Proof.
  unfold reports. rewrite in_flat_map. split.
  - intros [[w r|w e] [I H]]; [|easy]. destruct (f w r) eqn:F; [|easy].
    destruct H as [->|[]]. now exists w.
  - intros [w [I F]]. exists (RowR w rp). split; [exact I|]. rewrite F. now left.
Qed.
Lemma acceptb_ref v : acceptb v = true <-> v = Accept.
Proof. destruct v; split; easy. Qed.
Lemma by_list_ref (f : list AuthEntry -> bool) (P : list AuthEntry -> Prop) e rp :
  (forall L, f L = true <-> P L) ->
  (by_list f e rp = true <-> exists L, Right pi g e rp L /\ P L).
Proof.
  intro R. unfold by_list, Right. rewrite orb_true_iff, andb_true_iff, id_eqb_spec, !R. split.
  - intros [[A H]|H]; [exists (auth pi)|exists (reg_editors g)]; tauto.
  - intros [L [[[-> A]| ->] H]]; tauto.
Qed.
Lemma closed_ref rp : existsb (closesb rp) (reg_rows g) = true <->
  exists w e, Named g w e rp /\ KnownE p pi g e rp l.
Proof.
  rewrite existsb_exists. split.
  - intros [[w r|w e] [I H]]; [easy|]. simpl in H.
    rewrite !andb_true_iff, id_eqb_spec in H. destruct H as [T [S B]].
    exists w, e. split; [now split|]. split; [exact S|]. revert B. apply by_list_ref.
    intro L. apply knownb_ref.
  - intros [w [e [[I T] [S B]]]]. exists (RowE w e). split; [exact I|]. simpl.
    rewrite !andb_true_iff, id_eqb_spec. split; [exact T|]. split; [exact S|].
    revert B. apply by_list_ref. intro L. apply knownb_ref.
Qed.
Lemma objectsb_ref w rp : In (RowR w rp) (reg_rows g) ->
  (objectsb rp = true <-> Objection p pi g d l w rp).
Proof.
  intro I. unfold objectsb, Objection, Listed, KnownR, about, sigR.
  rewrite !andb_true_iff, negb_true_iff, id_eqb_spec, knownb_ref, <- not_true_iff_false, acceptb_ref.
  tauto.
Qed.
Lemma authenticb_ref rp : authenticb rp = true <-> Authentic p pi rp.
Proof.
  unfold authenticb, Authentic, sigR. rewrite andb_true_iff, existsb_exists.
  apply and_iff_compat_l. split; intros [a [I H]]; exists a; (split; [exact I|]);
    now rewrite andb_true_iff, !id_eqb_spec in *.
Qed.
Lemma acceptsb_ref rp : acceptsb rp = true <-> Accepts l rp.
Proof. unfold acceptsb, Accepts. now rewrite andb_true_iff, acceptb_ref, id_eqb_spec. Qed.
Lemma left_ref w rp : existsb (leavesb w rp) (reg_rows g) = true <-> Disowned p pi g w rp.
Proof.
  assert (forall w' o, leavesb w rp (RowR w' o) = true <->
    rc_claim (rep_core o) = rc_claim (rep_core rp) /\ rc_reviewer (rep_core o) = rc_reviewer (rep_core rp) /\
    rc_verdict (rep_core o) <> Accept /\ Authentic p pi o /\
    (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o))) as R.
  { intros w' o. cbn [leavesb]. now rewrite !andb_true_iff, orb_true_iff, !id_eqb_spec, negb_true_iff,
      <- not_true_iff_false, acceptb_ref, authenticb_ref, !Nat.leb_le. }
  rewrite existsb_exists. split.
  - intros [[w' o|w' e] [I H]]; [|easy]. exists w', o. split; [exact I|now apply R].
  - intros [w' [o [I H]]]. exists (RowR w' o). split; [exact I|now apply R].
Qed.
Lemma holdsb_ref w rp : In (RowR w rp) (reg_rows g) -> (holdsb w rp = true <->
  Listed g d w rp /\ Accepts l rp /\ TrustR p pi g w rp l /\
  ~ (exists w' e, Named g w' e rp /\ KnownE p pi g e rp l) /\ ~ Disowned p pi g w rp).
Proof.
  intro I. unfold holdsb, about, sigR, TrustR, Listed.
  rewrite !andb_true_iff, !negb_true_iff, id_eqb_spec, acceptsb_ref, trustedb_ref, <- !not_true_iff_false,
    closed_ref, left_ref. tauto.
Qed.
Lemma accs_ref rp : In rp accs <-> AccOn p pi g d l rp.
Proof.
  unfold accs. rewrite reports_in. split; intros [w H]; exists w.
  - now apply holdsb_ref.
  - assert (In (RowR w rp) (reg_rows g)) as I by apply H. split; [exact I|now apply holdsb_ref].
Qed.
Lemma answered_ref rp : existsb (answersb rp) (reg_rows g) = true <-> Answered p pi g d l rp.
Proof.
  rewrite existsb_exists. split.
  - intros [[w r|w e] [I H]]; [easy|]. simpl in H.
    rewrite !andb_true_iff, id_eqb_spec in H. destruct H as [T [S [B C]]].
    exists w, e. split; [now split|]. split; [split; [exact S|]|].
    + revert B. apply by_list_ref. intro L. apply trustedb_ref.
    + destruct (ec_act (ev_core e)) as [|n]; [now left|right].
      apply existsb_exists in C. destruct C as [a [J E]]. apply id_eqb_spec in E. subst n.
      exists a. split; [reflexivity|now apply accs_ref].
  - intros [w [e [[I T] [[S B] C]]]]. exists (RowE w e). split; [exact I|]. simpl.
    rewrite !andb_true_iff, id_eqb_spec. split; [exact T|]. split; [exact S|]. split.
    + revert B. apply by_list_ref. intro L. apply trustedb_ref.
    + destruct C as [->|[a [-> A]]]; [reflexivity|]. apply existsb_exists. exists a.
      split; [now apply accs_ref|now apply id_eqb_spec].
Qed.
Lemma negs_ref rp : In rp negs <-> NegOn p pi g d l rp.
Proof.
  unfold negs, NegOn. rewrite reports_in, <- answered_ref, not_true_iff_false. split.
  - intros [w [I H]]. apply andb_true_iff in H. rewrite negb_true_iff in H.
    split; [exists w; now apply objectsb_ref|easy].
  - intros [[w O] N]. assert (In (RowR w rp) (reg_rows g)) as I by apply O. exists w.
    split; [exact I|]. apply andb_true_iff. rewrite negb_true_iff.
    split; [now apply (objectsb_ref w)|exact N].
Qed.

(* ---------- What opens a translation ---------- *)
(* If no objection is in force, every objection has a trusted event that names it, and a
   replacement stands on an Accept in force. *)
Theorem every_objection_is_answered : (forall rp, ~ NegOn p pi g d l rp) ->
  forall w rp, Objection p pi g d l w rp -> Answered p pi g d l rp.
Proof.
  intros N w rp O. destruct (existsb (answersb rp) (reg_rows g)) eqn:S.
  - now apply answered_ref.
  - exfalso. apply (N rp). split; [now exists w|]. intro H. apply answered_ref in H. congruence.
Qed.
End Force.

(* ---------- Only a trusted opening row opens ---------- *)
(* Any number of rows joins the registry. If none of them is a trusted Accept or a trusted event on
   an objection, no Accept gains force and no objection loses it. *)
Theorem only_an_opening_row_opens p pi ppid eds rows new d l :
  let g := mkRegistry ppid eds rows in let g' := mkRegistry ppid eds (rows ++ new) in
  (forall x, In x new -> ~ Opens p pi g' d l x) ->
  (forall rp, AccOn p pi g' d l rp -> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi g d l rp -> NegOn p pi g' d l rp).
Proof.
  intros g g' N.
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

(* ---------- An event acts on the report it names ---------- *)
Section Local.
Variables (p : ReviewParams) (pi : Policy) (g g' : Registry) (d : Digest) (l : Lang).
Hypothesis same_editors : reg_editors g' = reg_editors g.
(* The rows about one report: its own rows and the events that name it. *)
Definition SameOn (id : ReportId) : Prop :=
  (forall w rp, repid rp = id -> (In (RowR w rp) (reg_rows g') <-> In (RowR w rp) (reg_rows g))) /\
  (forall w e, ec_target (ev_core e) = id ->
    (In (RowE w e) (reg_rows g') <-> In (RowE w e) (reg_rows g))).
(* The objections of one reviewer to the translation. *)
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
Lemma named_same w e rp : SameOn (repid rp) -> (Named g' w e rp <-> Named g w e rp).
Proof. intros [_ E]. unfold Named. split; intros [J Q]; (split; [now apply E|exact Q]). Qed.
Lemma objection_same w rp : SameOn (repid rp) ->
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
Theorem accept_is_local rp : SameOn (repid rp) -> SameBy (rc_reviewer (rep_core rp)) ->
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

(* An objection depends also on the Accept that replaces it. *)
Theorem objection_is_local rp : SameOn (repid rp) ->
  (forall w e a, Named g w e rp -> ec_act (ev_core e) = Supersede (repid a) ->
    SameOn (repid a) /\ SameBy (rc_reviewer (rep_core a))) ->
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros R X.
  assert (Answered p pi g' d l rp <-> Answered p pi g d l rp) as St.
  { split; intros [w [e [N [T C]]]]; exists w, e.
    - assert (Named g w e rp) as M by now apply named_same. split; [exact M|].
      split; [now apply trustE_same|]. destruct C as [C|[a [C A]]]; [now left|right].
      exists a. split; [exact C|]. destruct (X w e a M C). now apply accept_is_local.
    - split; [now apply named_same|]. split; [now apply trustE_same|].
      destruct C as [C|[a [C A]]]; [now left|right]. exists a. split; [exact C|].
      destruct (X w e a N C). now apply accept_is_local. }
  unfold NegOn. rewrite St. split; intros [[w O] N]; (split; [|exact N]); exists w;
    now apply objection_same.
Qed.
End Local.

(* The order and the repetition of the rows do not matter. *)
Theorem rows_are_a_set p pi g g' d l rp : reg_editors g' = reg_editors g ->
  (forall x, In x (reg_rows g') <-> In x (reg_rows g)) ->
  (AccOn p pi g' d l rp <-> AccOn p pi g d l rp) /\
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros E S.
  assert (forall id, SameOn g g' id) as A by (intro id; split; intros; apply S).
  assert (forall who, SameBy g g' d who) as B by (intros who w r _ _ _; apply S).
  split; [now apply accept_is_local|]. apply objection_is_local; auto.
Qed.

Print Assumptions BIND.
Print Assumptions claim_of_the_unit.
Print Assumptions accs_ref.
Print Assumptions negs_ref.
Print Assumptions every_objection_is_answered.
Print Assumptions only_an_opening_row_opens.
Print Assumptions accept_is_local.
Print Assumptions objection_is_local.
Print Assumptions rows_are_a_set.

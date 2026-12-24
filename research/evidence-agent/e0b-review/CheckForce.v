(* Step B.1. The binding of a report to a translation and the effect of a row on the force of the
   reports, for every registry and every parameter. Not a result of W9. *)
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
Definition accs : list Report := flat_map (fun x => match x with
  | RowR w rp => if about rp && (acceptb (rc_verdict (rep_core rp)) && (sigR rp &&
      (trustedb pi g (auth pi) (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp))
         (rc_key (rep_core rp)) l w && negb (existsb (closesb rp) (reg_rows g))))) then [rp] else []
  | _ => [] end) (reg_rows g).
Definition answersb (rp : Report) (x : Row) : bool := match x with
  | RowE w e => id_eqb (ec_target (ev_core e)) (repid rp) && (sigE e && (by_list (fun L =>
      trustedb pi g L (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) l w) e rp &&
      match ec_act (ev_core e) with
      | Withdraw => true | Supersede n => existsb (fun a => id_eqb n (repid a)) accs end))
  | _ => false end.
Definition negs : list Report := flat_map (fun x => match x with
  | RowR w rp => if about rp && (negb (acceptb (rc_verdict (rep_core rp))) && (sigR rp &&
      (knownb (auth pi) (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp))
         (rc_key (rep_core rp)) l && negb (existsb (answersb rp) (reg_rows g))))) then [rp] else []
  | _ => [] end) (reg_rows g).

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
Lemma accs_ref rp : In rp accs <-> AccOn p pi g d l rp.
Proof.
  unfold accs. rewrite in_flat_map. split.
  - intros [[w r|w e] [I H]]; [|easy].
    destruct (_ && _) eqn:B in H; [|easy]. destruct H as [->|[]].
    rewrite !andb_true_iff, negb_true_iff in B. destruct B as [D [V [S [T N]]]]. split.
    + exists w. apply id_eqb_spec in D. split; [now split|]. split; [|split].
      * now destruct (rc_verdict (rep_core rp)).
      * exact S.
      * now apply trustedb_ref.
    + intro K. apply closed_ref in K. congruence.
  - intros [[w [[I D] [V [S T]]]] N]. exists (RowR w rp). split; [exact I|].
    unfold about. rewrite (proj2 (id_eqb_spec _ _ _) D), V. unfold sigR. rewrite S.
    rewrite (proj2 (trustedb_ref _ _ _ _ _ _ _ _) T). simpl.
    destruct (existsb (closesb rp) (reg_rows g)) eqn:C; [|now left].
    exfalso. now apply N, closed_ref.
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
  unfold negs. rewrite in_flat_map. split.
  - intros [[w r|w e] [I H]]; [|easy].
    destruct (_ && _) eqn:B in H; [|easy]. destruct H as [->|[]].
    rewrite !andb_true_iff, !negb_true_iff in B. destruct B as [D [V [S [T N]]]]. split.
    + exists w. apply id_eqb_spec in D. split; [now split|]. split; [|split].
      * intro E. now rewrite E in V.
      * exact S.
      * now apply knownb_ref.
    + intro K. apply answered_ref in K. congruence.
  - intros [[w [[I D] [V [S T]]]] N]. exists (RowR w rp). split; [exact I|].
    unfold about. rewrite (proj2 (id_eqb_spec _ _ _) D). unfold sigR. rewrite S.
    rewrite (proj2 (knownb_ref _ _ _ _ _) T).
    destruct (rc_verdict (rep_core rp)); [easy| |]; simpl;
      (destruct (existsb (answersb rp) (reg_rows g)) eqn:C; [|now left]);
      exfalso; now apply N, answered_ref.
Qed.

(* ---------- What opens a translation ---------- *)
(* If no objection is in force, every objection has a trusted event that names it, and a
   replacement stands on an Accept in force. *)
Theorem every_objection_is_answered : (forall rp, ~ NegOn p pi g d l rp) ->
  forall rp, Objection p pi g d l rp -> Answered p pi g d l rp.
Proof.
  intros N rp O. destruct (existsb (answersb rp) (reg_rows g)) eqn:S.
  - now apply answered_ref.
  - exfalso. apply (N rp). split; [exact O|]. intro H. apply answered_ref in H. congruence.
Qed.
End Force.

(* ---------- A closing row opens nothing ---------- *)
(* The opening rows are an Accept on the claim and an event that names an objection to it. *)
Definition Opening (rows : list Row) (d : Digest) (x : Row) : Prop := match x with
  | RowR _ rp => rc_claim (rep_core rp) = d /\ rc_verdict (rep_core rp) = Accept
  | RowE _ e => exists w rp, In (RowR w rp) rows /\ rc_claim (rep_core rp) = d /\
      rc_verdict (rep_core rp) <> Accept /\ ec_target (ev_core e) = repid rp end.

Theorem closing_row_opens_nothing p pi ppid eds rows x d l : ~ Opening (rows ++ [x]) d x ->
  let g := mkRegistry ppid eds rows in let g' := mkRegistry ppid eds (rows ++ [x]) in
  (forall rp, AccOn p pi g' d l rp -> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi g d l rp -> NegOn p pi g' d l rp).
Proof.
  intros N g g'.
  assert (forall L who pr k l0 w, Trusted pi g' L who pr k l0 w <-> Trusted pi g L who pr k l0 w)
    as Tr by (intros; reflexivity).
  assert (forall rp, AccOn p pi g' d l rp -> AccOn p pi g d l rp) as Acc.
  { intros rp [[w [[I D] [V T]]] K]. simpl in I. apply in_app_or in I. split.
    - destruct I as [I|[E|[]]]; [exists w; split; [now split|now split]|].
      exfalso. apply N. rewrite E. now split.
    - intros [w' [e [[J Q] H]]]. apply K. exists w', e. split; [|exact H].
      split; [apply in_or_app; now left|exact Q]. }
  split; [exact Acc|]. intros rp [[w [[I D] [V K]]] S]. split.
  - exists w. split; [split; [apply in_or_app; now left|exact D]|now split].
  - intros [w' [e [[J Q] [T C]]]]. simpl in J. apply in_app_or in J.
    destruct J as [J|[E|[]]].
    + apply S. exists w', e. split; [now split|]. split; [exact T|].
      destruct C as [C|[a [C A]]]; [now left|right]. exists a. split; [exact C|now apply Acc].
    + apply N. rewrite E. exists w, rp. split; [apply in_or_app; now left|]. easy.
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

Theorem accept_is_local rp : SameOn (repid rp) -> (AccOn p pi g' d l rp <-> AccOn p pi g d l rp).
Proof.
  intros [R E]. unfold AccOn, Listed, Named. split; intros [[w [[I D] [V [S T]]]] N]; split.
  - exists w. split; [split; [now apply R|exact D]|]. split; [exact V|]. split; [exact S|].
    now apply trusted_same.
  - intros [w' [e [[J Q] K]]]. apply N. exists w', e.
    split; [split; [now apply E|exact Q]|now apply knownE_same].
  - exists w. split; [split; [now apply R|exact D]|]. split; [exact V|]. split; [exact S|].
    now apply trusted_same.
  - intros [w' [e [[J Q] K]]]. apply N. exists w', e.
    split; [split; [now apply E|exact Q]|now apply knownE_same].
Qed.

(* An objection depends also on the Accept that replaces it. *)
Theorem objection_is_local rp : SameOn (repid rp) ->
  (forall w e n, Named g w e rp -> ec_act (ev_core e) = Supersede n -> SameOn n) ->
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros [R E] X.
  assert (Answered p pi g' d l rp <-> Answered p pi g d l rp) as St.
  { split; intros [w [e [[J Q] [T C]]]]; exists w, e.
    - assert (Named g w e rp) as M by (split; [now apply E|exact Q]). split; [exact M|].
      split; [now apply trustE_same|]. destruct C as [C|[a [C A]]]; [now left|right].
      exists a. split; [exact C|]. apply accept_is_local; [now apply (X w e)|exact A].
    - split; [split; [now apply E|exact Q]|]. split; [now apply trustE_same|].
      destruct C as [C|[a [C A]]]; [now left|right]. exists a. split; [exact C|].
      apply accept_is_local; [now apply (X w e)|exact A]. }
  unfold NegOn. rewrite St. unfold Objection, Listed.
  split; intros [[w [[I D] H]] N]; (split; [|exact N]); exists w;
    (split; [split; [now apply R|exact D]|exact H]).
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
  split; [now apply accept_is_local|]. apply objection_is_local; auto.
Qed.

Print Assumptions BIND.
Print Assumptions claim_of_the_unit.
Print Assumptions accs_ref.
Print Assumptions negs_ref.
Print Assumptions every_objection_is_answered.
Print Assumptions closing_row_opens_nothing.
Print Assumptions accept_is_local.
Print Assumptions objection_is_local.
Print Assumptions rows_are_a_set.

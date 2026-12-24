(* The status of a translation: exactly one branch holds, what time does to it and what never
   raises it, for every registry and every parameter. Not a result of W9. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types GenericSpec GenericAlg GenericRefl
  OrderInstances ManifestAlg ManifestRefl InputSpec E0bReview CheckForce CheckAuthority.
Import ListNotations.

Definition PairOrder : StrictOrder (ProtoId * ReportId) := LexOrder (IdOrder _) (IdOrder _).
Example the_order_of_pairs x y : PairLt x y = order_lt PairOrder x y := eq_refl.

(* ---------- Exactly one branch ---------- *)
Section Decision.
Variables (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t : Time).

Definition entry_of (rp : Report) : ProtoId * ReportId := (rc_proto (rep_core rp), repid rp).
Definition valid_pairs (g : Registry) : list (ProtoId * ReportId) :=
  map entry_of (filter (fun rp => t <? rc_exp (rep_core rp))
    (accs p pi g (rv_claim p cc) (cc_tlang cc))).
Definition st_b : Outcome := match rv with
  | None => Withheld review_unavailable
  | Some g => if id_eqb (reg_ppid g) (policy_id pi) then
      match negs p pi g (rv_claim p cc) (cc_tlang cc), sort_uniq PairOrder (valid_pairs g) with
      | _ :: _, _ => Withheld review_negative
      | [], [] => Admitted_as Unreviewed_b
      | [], V => Admitted_as (Reviewed V) end
    else Withheld review_unavailable
  end.

Lemma valid_pairs_ref g x : In x (valid_pairs g) <-> VSet p pi cc t g x.
Proof.
  unfold valid_pairs, VSet, ValidAcc. rewrite in_map_iff. split.
  - intros [rp [<- I]]. exists rp. apply filter_In in I. rewrite Nat.ltb_lt, accs_ref in I.
    now split.
  - intros [rp [A ->]]. exists rp. split; [reflexivity|]. apply filter_In.
    now rewrite Nat.ltb_lt, accs_ref.
Qed.

Lemma has_one g g' : Has pi rv g -> Has pi rv g' -> g = g'.
Proof. intros [E _] [E' _]. congruence. Qed.
Lemma no_neg g : negs p pi g (rv_claim p cc) (cc_tlang cc) = [] <-> ~ exists rp, Neg p pi cc g rp.
Proof.
  destruct (negs p pi g (rv_claim p cc) (cc_tlang cc)) as [|a r] eqn:E; split; try easy.
  - intros _ [rp N]. apply negs_ref in N. now rewrite E in N.
  - intro N. exfalso. apply N. exists a. apply negs_ref. rewrite E. now left.
Qed.

Lemma st_b_status : Status p pi rv cc t st_b.
Proof.
  unfold st_b. destruct rv as [g|]; [|intros [g [E _]]; easy].
  destruct (id_eqb (reg_ppid g) (policy_id pi)) eqn:H.
  2: { intros [g' [E P]]. injection E as <-. apply id_eqb_spec in P. congruence. }
  assert (Has pi (Some g) g) as Hg by (split; [reflexivity|now apply id_eqb_spec]).
  destruct (negs p pi g (rv_claim p cc) (cc_tlang cc)) as [|a r] eqn:N.
  2: { exists g. split; [exact Hg|]. exists a. apply negs_ref. rewrite N. now left. }
  apply no_neg in N. pose proof (LG_1 PairOrder (valid_pairs g)) as [St In'].
  destruct (sort_uniq PairOrder (valid_pairs g)) as [|x V] eqn:S.
  - exists g. split; [exact Hg|]. split; [exact N|]. intros [rp A].
    apply (In' (entry_of rp)), valid_pairs_ref. now exists rp.
  - exists g. split; [exact Hg|]. split; [exact N|]. split; [easy|]. split; [exact St|].
    intro y. now rewrite In', valid_pairs_ref.
Qed.

Lemma vset_nonempty g : (exists x, VSet p pi cc t g x) <-> exists rp, ValidAcc p pi cc t g rp.
Proof.
  split; [intros [x [rp [A _]]]; now exists rp|]. intros [rp A]. exists (entry_of rp). now exists rp.
Qed.
Lemma status_unique s s' : Status p pi rv cc t s -> Status p pi rv cc t s' -> s = s'.
Proof.
  assert (forall g V, CanonSet PairLt V (VSet p pi cc t g) -> V <> [] ->
    exists rp, ValidAcc p pi cc t g rp) as Some_.
  { intros g V [_ I] N. apply vset_nonempty. destruct V as [|x V]; [easy|].
    exists x. apply I. now left. }
  destruct s as [[]|[|V]], s' as [[]|[|V']]; simpl; intros H H'; try reflexivity;
    try (destruct H as [g [Hg H]]); try (destruct H' as [g' [Hg' H']]);
    try (exfalso; solve [apply H; now exists g'|apply H'; now exists g]);
    pose proof (has_one g g' Hg Hg') as <-; try (exfalso; tauto).
  - exfalso. apply H, (Some_ g V'); tauto.
  - exfalso. apply H', (Some_ g V); tauto.
  - do 2 f_equal. apply (LG_2 PairLt (order_irrefl _ PairOrder) (order_trans _ PairOrder) V V' _
      (proj2 (proj2 H)) (proj2 (proj2 H'))).
Qed.

Theorem status_ref s : Status p pi rv cc t s <-> s = st_b.
Proof.
  split; [intro H; exact (status_unique s st_b H st_b_status)|]. intros ->. exact st_b_status.
Qed.
Theorem one_branch : exists s, Status p pi rv cc t s /\ forall s', Status p pi rv cc t s' -> s' = s.
Proof. exists st_b. split; [exact st_b_status|]. intros s' H. now apply status_ref. Qed.

(* ---------- What stands behind an admitted translation ---------- *)
Theorem admitted_is_answered st : Status p pi rv cc t (Admitted_as st) -> exists g, Has pi rv g /\
  forall w rp, Objection p pi g (rv_claim p cc) (cc_tlang cc) w rp ->
    Answered p pi g (rv_claim p cc) (cc_tlang cc) rp.
Proof.
  intro H. assert (exists g, Has pi rv g /\ ~ exists rp, Neg p pi cc g rp) as [g [Hg N]]
    by (destruct st; destruct H as [g H]; exists g; tauto).
  exists g. split; [exact Hg|]. apply every_objection_is_answered. intros rp A. apply N. now exists rp.
Qed.
Theorem reviewed_is_held V : Status p pi rv cc t (Admitted_as (Reviewed V)) ->
  exists g, Has pi rv g /\ V <> [] /\ forall pr id, In (pr, id) V <-> exists w rp,
    repid rp = id /\ rc_proto (rep_core rp) = pr /\ Listed g (rv_claim p cc) w rp /\
    rc_verdict (rep_core rp) = Accept /\ TrustR p pi g w rp (cc_tlang cc) /\
    t < rc_exp (rep_core rp) /\
    ~ (exists w' e, Named g w' e rp /\ KnownE p pi g e rp (cc_tlang cc)) /\
    forall w' r, Objection p pi g (rv_claim p cc) (cc_tlang cc) w' r ->
      rc_reviewer (rep_core r) = rc_reviewer (rep_core rp) -> w' < w.
Proof.
  intros [g [Hg [_ [N [_ I]]]]]. exists g. split; [exact Hg|]. split; [exact N|]. intros pr id.
  rewrite I. split.
  - intros [rp [[[w [L [A [T [K O]]]]] X] E]]. injection E as -> ->. exists w, rp.
    repeat split; try easy; try apply L; try apply T. intros w' r B W.
    apply Nat.nle_gt. intro Z. apply O. now exists w', r.
  - intros [w [rp [<- [<- [L [A [T [X [K O]]]]]]]]]. exists rp. split; [|reflexivity].
    split; [|exact X]. exists w. split; [exact L|]. split; [exact A|]. split; [exact T|].
    split; [exact K|]. intros [w' [r [B [W Z]]]]. specialize (O w' r B W). lia.
Qed.
End Decision.

(* ---------- What never raises the status ---------- *)
Definition Below (s' s : Outcome) : Prop := match s', s with
  | Withheld _, _ => True
  | Admitted_as Unreviewed_b, Admitted_as _ => True
  | Admitted_as (Reviewed V'), Admitted_as (Reviewed V) => incl V' V
  | Admitted_as _, _ => False end.

Section Change.
Variables (p : ReviewParams) (cc : CC) (pi pi' : Policy) (g g' : Registry) (t t' : Time).
Hypothesis here : reg_ppid g = policy_id pi.
Hypothesis here' : reg_ppid g' = policy_id pi'.
Hypothesis no_new_accept : forall rp,
  AccOn p pi' g' (rv_claim p cc) (cc_tlang cc) rp -> AccOn p pi g (rv_claim p cc) (cc_tlang cc) rp.
Hypothesis no_lost_objection : forall rp,
  NegOn p pi g (rv_claim p cc) (cc_tlang cc) rp -> NegOn p pi' g' (rv_claim p cc) (cc_tlang cc) rp.
Hypothesis later : t <= t'.

Theorem status_never_rises s s' :
  Status p pi (Some g) cc t s -> Status p pi' (Some g') cc t' s' -> Below s' s.
Proof.
  assert (Has pi (Some g) g) as Hg by now split.
  assert (Has pi' (Some g') g') as Hg' by now split.
  assert (forall rp, ValidAcc p pi' cc t' g' rp -> ValidAcc p pi cc t g rp) as Va
    by (intros rp [A X]; split; [now apply no_new_accept|lia]).
  destruct s' as [w|[|V']]; [easy| |].
  - destruct s as [[]|st]; [| |easy]; simpl.
    + intros H _. apply H. now exists g.
    + intros [h [Hh [rp N]]] [h' [Hh' [Q _]]].
      rewrite (has_one _ _ _ _ Hh Hg) in N. rewrite (has_one _ _ _ _ Hh' Hg') in Q.
      apply Q. exists rp. now apply no_lost_objection.
  - intros H [h' [Hh' [Q [Ne [_ I']]]]].
    rewrite (has_one _ _ _ _ Hh' Hg') in Q. rewrite (has_one _ _ _ _ Hh' Hg') in I'.
    destruct s as [[]|[|V]]; simpl in *.
    + apply H. now exists g.
    + destruct H as [h [Hh [rp N]]]. rewrite (has_one _ _ _ _ Hh Hg) in N.
      apply Q. exists rp. now apply no_lost_objection.
    + destruct H as [h [Hh [_ E]]]. rewrite (has_one _ _ _ _ Hh Hg) in E. apply E.
      destruct V' as [|x V']; [easy|]. destruct (proj1 (I' x)) as [rp [A _]]; [now left|].
      exists rp. now apply Va.
    + destruct H as [h [Hh [_ [_ [_ I]]]]]. rewrite (has_one _ _ _ _ Hh Hg) in I.
      intros x J. apply I. apply I' in J. destruct J as [rp [A E]]. exists rp.
      split; [now apply Va|exact E].
Qed.
End Change.

Lemma vset_same p pi pi' g g' cc t t' :
  (forall rp, ValidAcc p pi' cc t' g' rp <-> ValidAcc p pi cc t g rp) ->
  forall x, VSet p pi' cc t' g' x <-> VSet p pi cc t g x.
Proof. intros E x. split; intros [rp [A X]]; exists rp; (split; [now apply E|exact X]). Qed.

Lemma same_status p pi pi' g g' cc t t' s :
  reg_ppid g = policy_id pi -> reg_ppid g' = policy_id pi' ->
  (forall rp, Neg p pi' cc g' rp <-> Neg p pi cc g rp) ->
  (forall rp, ValidAcc p pi' cc t' g' rp <-> ValidAcc p pi cc t g rp) ->
  Status p pi (Some g) cc t s -> Status p pi' (Some g') cc t' s.
Proof.
  intros P P' N A.
  assert (Has pi (Some g) g) as Hg by now split.
  assert (Has pi' (Some g') g') as Hg' by now split.
  destruct s as [[]|[|V]]; simpl.
  - intros H. exfalso. apply H. now exists g.
  - intros [h [Hh [rp Q]]]. rewrite (has_one _ _ _ _ Hh Hg) in Q. exists g'. split; [exact Hg'|].
    exists rp. now apply N.
  - intros [h [Hh [Q E]]]. rewrite (has_one _ _ _ _ Hh Hg) in Q, E. exists g'. split; [exact Hg'|].
    split; [intros [rp X]; apply Q; exists rp; now apply N|].
    intros [rp X]; apply E; exists rp; now apply A.
  - intros [h [Hh [Q [Ne [St I]]]]]. rewrite (has_one _ _ _ _ Hh Hg) in Q, I. exists g'.
    split; [exact Hg'|]. split; [intros [rp X]; apply Q; exists rp; now apply N|].
    split; [exact Ne|]. split; [exact St|]. intro x. rewrite I. symmetry. now apply vset_same.
Qed.

(* Time takes reports out of V and does nothing else. *)
Theorem time_withholds_nothing p pi rv cc t t' w :
  Status p pi rv cc t (Withheld w) <-> Status p pi rv cc t' (Withheld w).
Proof. destruct w; reflexivity. Qed.
Theorem time_never_raises p pi rv cc t t' s s' : t <= t' ->
  Status p pi rv cc t s -> Status p pi rv cc t' s' -> Below s' s.
Proof.
  intros L H H'. apply status_ref in H, H'. subst s s'. unfold st_b at 1.
  destruct rv as [g|]; [|exact I].
  destruct (id_eqb (reg_ppid g) (policy_id pi)) eqn:E; [|exact I].
  pose proof (proj1 (id_eqb_spec _ _ _) E) as P.
  pose proof (st_b_status p pi (Some g) cc t) as S. pose proof (st_b_status p pi (Some g) cc t') as S'.
  unfold st_b at 1 in S'. rewrite E in S'.
  exact (status_never_rises p cc pi pi g g t t' P P (fun _ A => A) (fun _ A => A) L _ _ S S').
Qed.
(* The status is the same up to the nearest end of an Accept in V. *)
Theorem status_holds_until_exp p pi rv cc t t' s : t <= t' ->
  (forall g rp, Has pi rv g -> ValidAcc p pi cc t g rp -> t' < rc_exp (rep_core rp)) ->
  (Status p pi rv cc t s <-> Status p pi rv cc t' s).
Proof.
  intros L X.
  assert (forall r, Status p pi rv cc t r -> Status p pi rv cc t' r) as F.
  { intros r H. assert ((exists g, Has pi rv g) \/ ~ exists g, Has pi rv g) as [[g [-> P]]|N].
    { destruct rv as [g|]; [|right; now intros [g [E _]]].
      destruct (id_eq_dec (reg_ppid g) (policy_id pi)) as [P|P]; [left; now exists g|right].
      intros [h [E Q]]. injection E as <-. contradiction. }
    - revert H. apply same_status; try easy. intro rp. split; intros [A E]; (split; [exact A|]).
      + lia.
      + now apply (X g).
    - destruct r as [[]|[|V]]; [exact H| | |]; destruct H as [h [Hh _]]; exfalso; apply N;
        now exists h. }
  split; [apply F|]. intro H. apply status_ref in H.
  rewrite <- (proj1 (status_ref p pi rv cc t' _) (F _ (st_b_status p pi rv cc t))) in H.
  subst s. exact (st_b_status p pi rv cc t).
Qed.

(* A revision that a device accepts by S8 after the pair (pi, g): the earlier rows stand first, both
   lists are changed by S7, any rows are new. Without a new opening row the status does not rise. *)
Lemma new_rows_open_nothing p pi ppid eds rows new d l :
  (forall x, In x new -> ~ Opening (rows ++ new) d x) ->
  let g := mkRegistry ppid eds rows in let g' := mkRegistry ppid eds (rows ++ new) in
  (forall rp, AccOn p pi g' d l rp -> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi g d l rp -> NegOn p pi g' d l rp).
Proof.
  induction new as [|x new IH] using rev_ind; intros N g g'.
  - subst g g'. rewrite app_nil_r. now split.
  - destruct IH as [A O].
    { intros y I Op. apply (N y); [apply in_or_app; now left|]. rewrite app_assoc.
      destruct y as [w rp|w e]; [exact Op|]. destruct Op as (w' & rp & J & H).
      exists w', rp. split; [apply in_or_app; now left|exact H]. }
    subst g g'. rewrite app_assoc in N |- *.
    destruct (closing_row_opens_nothing p pi ppid eds (rows ++ new) x d l) as [A' O'].
    { apply N, in_or_app. right. now left. }
    split; intros rp H; [now apply A, A'|now apply O', O].
Qed.
Theorem revision_never_raises p pi pi' g g' new A1 A2 E1 E2 cc t t' s s' :
  reg_rows g' = reg_rows g ++ new -> auth pi' = A1 ++ A2 -> reg_editors g' = E1 ++ E2 ->
  Extends (reg_rows g) (auth pi) A1 A2 -> Extends (reg_rows g) (reg_editors g) E1 E2 ->
  reg_ppid g = policy_id pi -> reg_ppid g' = policy_id pi' -> t <= t' ->
  (forall x, In x new -> ~ Opening (reg_rows g') (rv_claim p cc) x) ->
  Status p pi (Some g) cc t s -> Status p pi' (Some g') cc t' s' -> Below s' s.
Proof.
  intros R A E Sa Se P P' L N. destruct g' as [ppid eds rows']. cbn [reg_rows reg_ppid reg_editors] in *.
  subst rows'. set (h := mkRegistry ppid eds (reg_rows g)).
  destruct (authority_never_opens p pi pi' g h A1 A2 E1 E2 eq_refl A E Sa Se (rv_claim p cc)
    (cc_tlang cc)) as [Ac Ne].
  destruct (new_rows_open_nothing p pi' ppid eds (reg_rows g) new (rv_claim p cc) (cc_tlang cc) N)
    as [Ac' Ne'].
  apply status_never_rises; try easy; intros rp H; [now apply Ac, Ac'|now apply Ne', Ne].
Qed.
(* Rotation and the end of an authority leave the status as it is. *)
Theorem rotation_keeps_the_status p pi pi' g g' A1 A2 E1 E2 cc t s :
  reg_rows g' = reg_rows g -> auth pi' = A1 ++ A2 -> reg_editors g' = E1 ++ E2 ->
  Extends (reg_rows g) (auth pi) A1 A2 -> Extends (reg_rows g) (reg_editors g) E1 E2 ->
  NewTriples A1 A2 -> NewTriples E1 E2 -> (forall k, RevK pi' g' k -> RevK pi g k) ->
  (forall b x, In b (A2 ++ E2) -> In x (reg_rows g) -> auth_key b <> row_key x) ->
  reg_ppid g = policy_id pi -> reg_ppid g' = policy_id pi' ->
  (Status p pi (Some g) cc t s <-> Status p pi' (Some g') cc t s).
Proof.
  intros R A E Sa Se Fa Fe V K P P'.
  destruct (rotation_changes_nothing p pi pi' g g' A1 A2 E1 E2 R A E Sa Se Fa Fe V K
    (rv_claim p cc) (cc_tlang cc)) as [Ac Ne].
  split; apply same_status; try easy; intro rp; unfold Neg, ValidAcc;
    try rewrite Ne; try rewrite Ac; reflexivity.
Qed.

Print Assumptions status_ref.
Print Assumptions one_branch.
Print Assumptions admitted_is_answered.
Print Assumptions reviewed_is_held.
Print Assumptions status_never_rises.
Print Assumptions time_withholds_nothing.
Print Assumptions time_never_raises.
Print Assumptions status_holds_until_exp.
Print Assumptions revision_never_raises.
Print Assumptions rotation_keeps_the_status.

(* W9. The status of a translation: HELD, TIME, FALL, OPEN and PART of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63), for every registry and every
   parameter. PART for a unit of gate_b is in TheoremsCons. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg PolicyRefl W2Types GenericSpec
  InputSpec ManifestAlg ManifestRefl ReviewSpec AdmissibleB RegistrySpec StatementsB
  ReviewAlg ReviewRefl TheoremsForce.
Import ListNotations.

(* ---------- ANS and HELD for an admitted translation ---------- *)
Section ForAdmitted.
Variables (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t : Time).

Theorem admitted_is_answered st : Status p pi rv cc t (Admitted_as st) -> exists g, Has pi rv g /\
  forall w rp, Objection p pi g (rv_claim p cc) (cc_tlang cc) w rp ->
    Answered p pi g (rv_claim p cc) (cc_tlang cc) rp.
Proof.
  intro H. assert (exists g, Has pi rv g /\ ~ exists rp, Neg p pi cc g rp) as [g [Hg N]]
    by (destruct st; destruct H as [g H]; exists g; tauto).
  exists g. split; [exact Hg|]. apply every_objection_is_answered. intros rp A. apply N. now exists rp.
Qed.
End ForAdmitted.
(* Stands is ValidAcc with Disowned written out, so Held says who stands behind V. *)
Lemma stands_is_valid p pi cc t g rp : (exists w, Stands p pi cc t g w rp) <-> ValidAcc p pi cc t g rp.
Proof.
  unfold ValidAcc, AccOn, Accepts. split.
  - intros (w & L & A & T & R & X & N & D). split; [|exact X]. exists w. repeat (split; [tauto|]).
    intros (w' & o & I & C & V & J & U & O). destruct L as [L Cl].
    destruct (D w' o (conj I (eq_trans C Cl)) J U V). lia.
  - intros [(w & L & [A T] & R & N & D) X]. exists w. repeat (split; [tauto|]). intros w' o [I C] J U V.
    destruct (Nat.lt_ge_cases w' w), (Nat.lt_ge_cases (rc_iss (rep_core o)) (rc_iss (rep_core rp)));
      try tauto; exfalso; apply D; exists w', o; destruct L as [_ Cl]; rewrite Cl; tauto.
Qed.
(* HELD. *)
Theorem reviewed_is_held p pi rv cc t V : Status p pi rv cc t (Admitted_as (Reviewed V)) ->
  exists g, Has pi rv g /\ Held p pi cc t g V.
Proof.
  intros (g & H & _ & N & [_ K]). exists g. split; [exact H|]. split; [exact N|]. intros pr id.
  rewrite K. split.
  - intros (rp & A & E). injection E as -> ->. apply stands_is_valid in A as [w S]. now exists w, rp.
  - intros (w & rp & <- & <- & S). exists rp. split; [|reflexivity]. apply stands_is_valid. now exists w.
Qed.

(* ---------- FALL ---------- *)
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

(* ---------- TIME ---------- *)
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
(* The status is the same up to the nearest end of Ends. *)
Theorem status_holds_until_exp p pi rv cc t t' s : t <= t' ->
  (forall b, Ends p pi rv cc t b -> t' < b) ->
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
      + apply X. now exists g, rp.
    - destruct r as [[]|[|V]]; [exact H| | |]; destruct H as [h [Hh _]]; exfalso; apply N;
        now exists h. }
  split; [apply F|]. intro H. apply status_ref in H.
  rewrite <- (proj1 (status_ref p pi rv cc t' _) (F _ (st_b_status p pi rv cc t))) in H.
  subst s. exact (st_b_status p pi rv cc t).
Qed.

(* ---------- OPEN ---------- *)
(* After a revision that continues the pair (pi, g) only a new trusted opening row can raise the
   status. *)
Theorem revision_never_raises p pi pi' g g' new cc t t' s s' :
  reg_ppid g = policy_id pi -> reg_ppid g' = policy_id pi' -> Continues pi g pi' g' -> t <= t' ->
  reg_rows g' = reg_rows g ++ new ->
  (forall x, In x new -> ~ Opens p pi' g' (rv_claim p cc) (cc_tlang cc) x) ->
  Status p pi (Some g) cc t s -> Status p pi' (Some g') cc t' s' -> Below s' s.
Proof.
  intros P P' (_ & Sa & Se) L R N.
  (* The lists change first, then the rows are added. *)
  set (h := mkRegistry (reg_ppid g') (reg_editors g') (reg_rows g)).
  destruct (authority_never_opens p pi pi' g h eq_refl Sa Se (rv_claim p cc) (cc_tlang cc)) as [Ac Ne].
  destruct (only_an_opening_row_opens p pi' h g' new (rv_claim p cc) (cc_tlang cc) eq_refl R N)
    as [Ac' Ne'].
  apply (status_never_rises p cc pi pi' g g' t t' P P'); [| |exact L]; intros rp H;
    [now apply Ac, Ac'|now apply Ne', Ne].
Qed.
(* Rotation leaves the status as it is. *)
Theorem rotation_keeps_the_status p pi pi' g g' cc t s :
  reg_ppid g = policy_id pi -> reg_ppid g' = policy_id pi' -> reg_rows g' = reg_rows g ->
  S7 (reg_rows g) (auth pi) (auth pi') -> S7 (reg_rows g) (reg_editors g) (reg_editors g') ->
  (forall x, In x (reg_rows g) -> SignedRow p x -> RevK pi' g' (row_key x) -> RevK pi g (row_key x)) ->
  (forall b x, In b (skipn (length (auth pi)) (auth pi') ++
      skipn (length (reg_editors g)) (reg_editors g')) ->
    In x (reg_rows g) -> SignedRow p x -> auth_key b <> row_key x) ->
  (Status p pi (Some g) cc t s <-> Status p pi' (Some g') cc t s).
Proof.
  intros P P' R Sa Se V K.
  destruct (rotation_changes_nothing p pi pi' g g' R Sa Se (rv_claim p cc) (cc_tlang cc) V K)
    as [Ac Ne].
  split; apply same_status; try easy; intro rp; unfold Neg, ValidAcc;
    try rewrite Ne; try rewrite Ac; reflexivity.
Qed.

(* ---------- PART ---------- *)
Section Restriction.
Variables (p : ReviewParams) (pi : Policy) (g g' : Registry) (d : Digest) (l : Lang).
Hypothesis part : Part g g' d.
Lemma part_revk k : RevK pi g' k <-> RevK pi g k.
Proof. unfold RevK. now rewrite (proj1 (proj2 part)). Qed.
Lemma part_trusted L who pr k w : Trusted pi g' L who pr k l w <-> Trusted pi g L who pr k l w.
Proof.
  unfold Trusted. split; intros [a (G & C & W & V)]; exists a; repeat split; try easy;
    intro R; now apply V, part_revk.
Qed.
Lemma part_knownE e rp : KnownE p pi g' e rp l <-> KnownE p pi g e rp l.
Proof. unfold KnownE, Right. now rewrite (proj1 (proj2 part)). Qed.
Lemma part_trustE w e rp : TrustE p pi g' w e rp l <-> TrustE p pi g w e rp l.
Proof.
  unfold TrustE, Right. rewrite (proj1 (proj2 part)).
  split; intros [S [L [R T]]]; (split; [exact S|]); exists L; (split; [exact R|]);
    now apply part_trusted.
Qed.
Lemma part_listed w rp : Listed g' d w rp <-> Listed g d w rp.
Proof.
  destruct part as (_ & _ & Sub & Sup). unfold Listed. split; intros [I D]; (split; [|exact D]).
  - now apply Sub.
  - now apply Sup.
Qed.
Lemma part_named w w' e rp : Listed g d w rp -> (Named g' w' e rp <-> Named g w' e rp).
Proof.
  intros [I D]. destruct part as (_ & _ & Sub & Sup). unfold Named.
  split; intros [J Q]; (split; [|exact Q]).
  - now apply Sub.
  - apply Sup; [exact J|]. now exists w, rp.
Qed.
Lemma part_objection w rp : Objection p pi g' d l w rp <-> Objection p pi g d l w rp.
Proof. unfold Objection. now rewrite part_listed. Qed.
Lemma part_disowned w rp : rc_claim (rep_core rp) = d -> (Disowned p pi g' w rp <-> Disowned p pi g w rp).
Proof.
  intro D. destruct part as (_ & _ & Sub & Sup). split; intros (w' & o & I & C & H); exists w', o;
    (split; [|split; [exact C|exact H]]); [now apply Sub|]. apply Sup; [exact I|]. cbn. congruence.
Qed.
Lemma part_accept rp : AccOn p pi g' d l rp <-> AccOn p pi g d l rp.
Proof.
  unfold AccOn. split; intros [w (I & V & T & K & O)]; exists w.
  - apply part_listed in I. split; [exact I|]. split; [exact V|].
    split; [destruct T as [S T]; split; [exact S|now apply part_trusted]|]. split.
    + intros [w' [e [N H]]]. apply K. exists w', e. split; [now apply (part_named w)|].
      now apply part_knownE.
    + intro H. now apply O, (part_disowned w rp (proj2 I)).
  - split; [now apply part_listed|]. split; [exact V|].
    split; [destruct T as [S T]; split; [exact S|now apply part_trusted]|]. split.
    + intros [w' [e [N H]]]. apply K. exists w', e. split; [now apply (part_named w) in N|].
      now apply part_knownE.
    + intro H. now apply O, (part_disowned w rp (proj2 I)).
Qed.
Lemma part_objects rp : NegOn p pi g' d l rp <-> NegOn p pi g d l rp.
Proof.
  assert (forall w, Listed g d w rp -> (Answered p pi g' d l rp <-> Answered p pi g d l rp)) as An.
  { intros w I. unfold Answered. split; intros [w' [e (N & T & C)]]; exists w', e;
      (split; [now apply (part_named w)|]); (split; [now apply part_trustE|]);
      (destruct C as [C|[a [C A]]]; [now left|right]); exists a; (split; [exact C|]);
      now apply part_accept. }
  unfold NegOn. split; intros [[w O] N].
  - apply part_objection in O. split; [now exists w|]. intro H. apply N.
    apply (An w); [exact (proj1 O)|exact H].
  - split; [exists w; now apply part_objection|]. intro H. apply N.
    apply (An w); [exact (proj1 O)|exact H].
Qed.
End Restriction.
Lemma part_status p pi g g' cc t s : Part g g' (rv_claim p cc) ->
  (Status p pi (Some g') cc t s <-> Status p pi (Some g) cc t s).
Proof.
  intro P. pose proof (part_accept p pi g g' _ (cc_tlang cc) P) as A.
  pose proof (part_objects p pi g g' _ (cc_tlang cc) P) as N. destruct P as (Pp & _).
  destruct (id_eq_dec (reg_ppid g) (policy_id pi)) as [E|E].
  - split; apply same_status; try easy; try congruence; intro rp; unfold Neg, ValidAcc;
      try rewrite N; try rewrite A; reflexivity.
  - assert (forall x, Has pi (Some g') x -> False) as X'
      by (intros x [F Q]; injection F as <-; congruence).
    assert (forall x, Has pi (Some g) x -> False) as X
      by (intros x [F Q]; injection F as <-; congruence).
    destruct s as [[]|[|V]]; simpl; split; intro S; try (intros [x F]; eauto; fail);
      destruct S as [x [F _]]; exfalso; eauto.
Qed.
(* The status and the set Ends are the same. *)
Theorem part_status_and_ends p pi g g' cc t : Part g g' (rv_claim p cc) ->
  (forall s, Status p pi (Some g') cc t s <-> Status p pi (Some g) cc t s) /\
  forall b, Ends p pi (Some g') cc t b <-> Ends p pi (Some g) cc t b.
Proof.
  intro P. split; [intro s; now apply part_status|]. intro b.
  pose proof (part_accept p pi g g' _ (cc_tlang cc) P) as A. destruct P as (Pp & _).
  split; intros [h [rp [[E Q] [[F X] B]]]]; injection E as <-.
  - exists g, rp. split; [split; [reflexivity|congruence]|]. split; [|exact B].
    split; [now apply A|exact X].
  - exists g', rp. split; [split; [reflexivity|congruence]|]. split; [|exact B].
    split; [now apply A|exact X].
Qed.
Lemma part_ends p pi g g' cc t : Part g g' (rv_claim p cc) -> forall cap v,
  EndOK p pi (Some g') cc t cap v <-> EndOK p pi (Some g) cc t cap v.
Proof. intros P cap v. apply MinOK_ext, (proj2 (part_status_and_ends p pi g g' cc t P)). Qed.

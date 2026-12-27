(* S8 of ../E0B.md for every policy, registry and parameter: an accepted row acts at the gate, a device
   takes every later pair and never an earlier one. Not a result of W9. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec CodecSpec
  E0bReview E0bGate E0bCodec CheckAuthority E0bReach.
Import ListNotations.

Section Rows.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).

(* ---------- Trust implies a known author ---------- *)
Lemma trusted_known pi g L who pr k l w : Trusted pi g L who pr k l w -> Known L who pr k l.
Proof. intros [a [G [C _]]]. exists a. rewrite G. split; [now left|exact C]. Qed.
Lemma trustR_known pi g w rp l : TrustR p pi g w rp l -> KnownR p pi rp l.
Proof. intros [S T]. split; [exact S|]. exact (trusted_known _ _ _ _ _ _ _ _ T). Qed.
Lemma trustE_known pi g w e rp l : TrustE p pi g w e rp l -> KnownE p pi g e rp l.
Proof.
  intros [S [L [R T]]]. split; [exact S|]. exists L. split; [exact R|].
  exact (trusted_known _ _ _ _ _ _ _ _ T).
Qed.

(* ---------- An accepted row acts ---------- *)
(* The author is known for the language that the report names, and trusted until the key is revoked. *)
Definition Acts (pi : Policy) (g : Registry) (x : Row) : Prop := match x with
  | RowR w rp => let l := rc_tlang (rep_core rp) in Formed s Hash n w rp /\ KnownR p pi rp l /\
      (~ RevK pi g (rc_key (rep_core rp)) -> TrustR p pi g w rp l)
  | RowE w e => exists rp, let l := rc_tlang (rep_core rp) in Refers g w e rp /\ KnownE p pi g e rp l /\
      (~ RevK pi g (ec_key (ev_core e)) -> TrustE p pi g w e rp l) end.
Lemma refers_more g g' w e rp : incl (reg_rows g) (reg_rows g') -> Refers g w e rp -> Refers g' w e rp.
Proof.
  intros I ([w0 J] & Q & N). split; [exists w0; now apply I|]. split; [exact Q|]. intros new A.
  destruct (N new A) as (D & w1 & r1 & K & H). split; [exact D|]. exists w1, r1. split; [now apply I|exact H].
Qed.
Lemma row_joins pi g x : Joins s Hash n p pi g x -> Acts pi (with_row g x) x.
Proof.
  intros [_ J]. destruct x as [w rp|w e].
  - destruct J as (F & T & _). split; [exact F|]. split; [now apply (trustR_known pi g w)|now intros _].
  - destruct J as (rp & R & T). exists rp. split; [apply (refers_more g); [now apply incl_appl, incl_refl|exact R]|].
    split; [exact (trustE_known _ _ _ _ _ _ T)|now intros _].
Qed.
(* A step of the issuer keeps what holds of the authors: P is Known, or Known with trust. *)
Lemma step_keeps (pi : Policy) (g : Registry) (pi' : Policy) (g' : Registry) :
  Step s Hash n p pi g pi' g' ->
  ((forall x, In x (reg_rows g) -> RowOk s Hash n p pi g x) -> forall x, In x (reg_rows g') -> RowOk s Hash n p pi' g' x) /\
  ((forall x, In x (reg_rows g) -> Acts pi g x) -> forall x, In x (reg_rows g') -> Acts pi' g' x).
Proof.
  intros [pi1 g1 x J|pi1 g1 pi2 g2 _ _ R (A1 & A2 & A & Sa & Na) (E1 & E2 & E & Se & Ne)].
  - pose proof (row_joins _ _ _ J) as New.
    assert (incl (reg_rows g1) (reg_rows (with_row g1 x))) as Up by apply incl_appl, incl_refl.
    split; intros H y I; cbn [with_row reg_rows] in I; apply in_app_or in I; destruct I as [I|[<-|[]]].
    + specialize (H y I). destruct y as [w rp|w e]; [exact H|]. destruct H as (rp & Q & K). exists rp.
      split; [now apply (refers_more g1)|exact K].
    + destruct x as [w rp|w e]; [destruct New as (F & K & _); now split|].
      destruct New as (rp & Q & K & _). now exists rp.
    + specialize (H y I). destruct y as [w rp|w e]; [exact H|]. destruct H as (rp & Q & K). exists rp.
      split; [now apply (refers_more g1)|exact K].
    + exact New.
  - assert (incl (reg_rows g1) (reg_rows g2)) as Up by (rewrite R; apply incl_refl).
    assert (forall k, ~ RevK pi2 g2 k -> ~ RevK pi1 g1 k) as Rv.
    { intros k V Q. apply V. exact (revk_grows pi1 pi2 g1 g2 A1 A2 E1 E2 A E Sa Se k Q). }
    pose proof (fun rp => knownR_grows p pi1 pi2 g1 A1 A2 A Sa rp (rc_tlang (rep_core rp))) as KR.
    pose proof (fun e rp => knownE_grows p pi1 pi2 g1 g2 A1 A2 E1 E2 A E Sa Se e rp (rc_tlang (rep_core rp))) as KE.
    split; intros H x I; rewrite R in I; specialize (H x I); destruct x as [w rp|w e].
    + destruct H as [F K]. split; [exact F|now apply KR].
    + destruct H as (rp & Q & K). exists rp. split; [now apply (refers_more g1)|now apply KE].
    + destruct H as (F & K & T). split; [exact F|]. split; [now apply KR|]. intro V.
      apply (proj1 (trust_until_revoked p pi1 pi2 g1 g2 A1 A2 E1 E2 A E Sa Se Na Ne _)); [exact I|].
      split; [apply T, Rv, V|exact V].
    + destruct H as (rp & Q & K & T). exists rp. split; [now apply (refers_more g1)|]. split; [now apply KE|].
      intro V. apply (proj2 (trust_until_revoked p pi1 pi2 g1 g2 A1 A2 E1 E2 A E Sa Se Na Ne _)); [exact I|].
      split; [apply T, Rv, V|exact V].
Qed.
Theorem accepted_rows_act pi g : Published s Hash n p pi g -> forall x, In x (reg_rows g) -> Acts pi g x.
Proof.
  intros (pi0 & g0 & _ & _ & R0 & L). induction L as [|pi1 g1 pi2 g2 _ IH St]; [rewrite R0; easy|].
  exact (proj2 (step_keeps _ _ _ _ St) IH).
Qed.
(* So in a registry that a device has taken every negative report is an objection to the translation with
   its claim and language, and no Accept is in force that its author has left. *)
Corollary accepted_objection_acts now pi g w rp : Fits s Hash n p now pi g -> In (RowR w rp) (reg_rows g) ->
  rc_verdict (rep_core rp) <> Accept ->
  Objection p pi g (rc_claim (rep_core rp)) (rc_tlang (rep_core rp)) w rp.
Proof.
  intros (_ & _ & _ & Ok & _) I V. split; [now split|]. split; [exact V|exact (proj2 (Ok _ I))].
Qed.
Corollary no_accept_after_an_objection now pi g d l a w' o : Fits s Hash n p now pi g -> AccOn p pi g d l a ->
  In (RowR w' o) (reg_rows g) -> rc_claim (rep_core o) = d -> rc_verdict (rep_core o) <> Accept ->
  rc_reviewer (rep_core o) = rc_reviewer (rep_core a) -> rc_iss (rep_core o) < rc_iss (rep_core a).
Proof.
  intros (_ & _ & _ & Ok & _) (w & [_ D] & _ & _ & _ & N) I C V W. apply Nat.nle_gt. intro L. apply N.
  exists w', o. split; [exact I|]. split; [congruence|]. split; [exact W|]. split; [exact V|]. split; [|now right].
  destruct (Ok _ I) as [_ [S (b & J & _)]]. split; [exact S|]. apply in_grants in J.
  destruct J as [J (E1 & _ & E3)]. now exists b.
Qed.

(* ---------- What a device takes ---------- *)
Lemma pairs_snoc {A} (R : A -> A -> Prop) l x : ForallOrdPairs R l -> (forall y, In y l -> R y x) ->
  ForallOrdPairs R (l ++ [x]).
Proof.
  induction 1 as [|a l F _ IH]; intro H; cbn [app]; [repeat constructor|]. constructor.
  - apply Forall_app. split; [exact F|]. constructor; [apply H; now left|constructor].
  - apply IH. intros y I. apply H. now right.
Qed.
Lemma step_fits now pi g pi' g' : Fits s Hash n p now pi g -> Step s Hash n p pi g pi' g' ->
  By now g' -> Fits s Hash n p now pi' g'.
Proof.
  intros (P & O & F & Ok & _) St. pose proof (proj1 (step_keeps _ _ _ _ St) Ok) as Ok'.
  destruct St as [pi g x [Fo _]|pi g pi' g' P' O' R _ _]; intro B.
  - split; [exact P|]. split; [exact O|]. split; [now apply pairs_snoc|]. now split.
  - split; [exact P'|]. split; [exact O'|]. split; [now rewrite R|]. now split.
Qed.
Lemma step_continues pi g pi' g' : Step s Hash n p pi g pi' g' -> Continues pi g pi' g'.
Proof.
  intros [pi1 g1 x _|pi1 g1 pi2 g2 _ _ R Sa Se].
  - split; [now exists [x]|]. split; apply S7_stays.
  - split; [exists []; now rewrite R, app_nil_r|]. now split.
Qed.
Lemma continues_itself pi g : Continues pi g pi g.
Proof. split; [exists []; symmetry; apply app_nil_r|]. split; apply S7_stays. Qed.
(* Revisions may be skipped: each one continues every earlier one. *)
Theorem revisions_compose pi1 g1 pi2 g2 pi3 g3 : Continues pi1 g1 pi2 g2 -> Continues pi2 g2 pi3 g3 ->
  Continues pi1 g1 pi3 g3.
Proof.
  intros ([x X] & A & E) ([y Y] & A' & E').
  assert (incl (reg_rows g1) (reg_rows g2)) as I by (rewrite X; apply incl_appl, incl_refl).
  split; [exists (x ++ y); now rewrite Y, X, app_assoc|].
  split; [exact (S7_composes _ _ _ _ _ I A A')|exact (S7_composes _ _ _ _ _ I E E')].
Qed.
Lemma later_shrinks now pi g pi' g' : Continues pi g pi' g' -> By now g' -> By now g.
Proof. intros ([new R] & _) B x I. apply B. rewrite R. apply in_or_app. now left. Qed.
(* A device with any pair that it has taken takes every pair that the issuer reaches from it. *)
Theorem later_pair_is_received now0 now pi g pi' g' : Fits s Hash n p now0 pi g ->
  Later s Hash n p pi g pi' g' -> By now g' ->
  Fits s Hash n p now pi' g' /\ Continues pi g pi' g'.
Proof.
  intros F L B.
  assert (Continues pi g pi' g') as C.
  { clear B. induction L as [|pi1 g1 pi2 g2 _ IH St]; [apply continues_itself|].
    exact (revisions_compose _ _ _ _ _ _ IH (step_continues _ _ _ _ St)). }
  split; [|exact C].
  assert (Fits s Hash n p now pi g) as F' by
    (destruct F as (P & O & D & Ok & _); exact (conj P (conj O (conj D (conj Ok (later_shrinks _ _ _ _ _ C B)))))).
  clear C F. induction L as [|pi1 g1 pi2 g2 _ IH St]; [exact F'|].
  apply (step_fits now pi1 g1); [|exact St|exact B].
  exact (IH (later_shrinks _ _ _ _ _ (step_continues _ _ _ _ St) B)).
Qed.
(* A new installation takes every published pair. *)
Theorem published_is_received now pi g : Published s Hash n p pi g -> By now g ->
  Fits s Hash n p now pi g.
Proof.
  intros (pi0 & g0 & P & O & R & L) B. refine (proj1 (later_pair_is_received 0 now pi0 g0 pi g _ L B)).
  split; [exact P|]. split; [exact O|]. unfold By. rewrite R. split; [constructor|]. now split.
Qed.
(* The way back is refused unless the rows and the lists are the same. *)
Theorem no_way_back pi g pi' g' : Continues pi g pi' g' -> Continues pi' g' pi g ->
  reg_rows g' = reg_rows g /\ auth pi' = auth pi /\ reg_editors g' = reg_editors g.
Proof.
  intros ([x R] & A & E) ([y R'] & A' & E'). split; [|split].
  - pose proof (f_equal (@length Row) R) as L. pose proof (f_equal (@length Row) R') as L'.
    rewrite length_app in L, L'. destruct x; [now rewrite R, app_nil_r|cbn [length] in L; lia].
  - exact (S7_no_way_back _ _ _ _ A A').
  - exact (S7_no_way_back _ _ _ _ E E').
Qed.
Lemma published_row pi g x : Published s Hash n p pi g -> Joins s Hash n p pi g x ->
  Published s Hash n p pi (with_row g x).
Proof.
  intros (pi0 & g0 & P & O & R & L) J. exists pi0, g0. split; [exact P|]. split; [exact O|].
  split; [exact R|]. exact (one_more _ _ _ _ _ _ _ _ _ _ L (a_row _ _ _ _ _ _ _ J)).
Qed.
Lemma published_empty pi g : reg_ppid g = policy_id pi -> OneOwner pi g -> reg_rows g = [] ->
  Published s Hash n p pi g.
Proof. intros P O R. exists pi, g. split; [exact P|]. split; [exact O|]. split; [exact R|apply the_same]. Qed.
End Rows.

Print Assumptions accepted_rows_act.
Print Assumptions accepted_objection_acts.
Print Assumptions no_accept_after_an_objection.
Print Assumptions revisions_compose.
Print Assumptions later_pair_is_received.
Print Assumptions published_is_received.
Print Assumptions no_way_back.

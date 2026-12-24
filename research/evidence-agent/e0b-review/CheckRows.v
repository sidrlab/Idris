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
  | RowR w rp => let c := rep_core rp in KnownR p pi rp (rc_tlang c) /\
      (~ RevK pi g (rc_key c) -> TrustR p pi g w rp (rc_tlang c))
  | RowE w e => exists w0 r, In (RowR w0 r) (reg_rows g) /\ repid r = ec_target (ev_core e) /\
      KnownE p pi g e r (rc_tlang (rep_core r)) /\
      (~ RevK pi g (ec_key (ev_core e)) -> TrustE p pi g w e r (rc_tlang (rep_core r))) end.
Theorem accepted_rows_act pi g : Published s Hash n p pi g -> forall x, In x (reg_rows g) -> Acts pi g x.
Proof.
  intros (pi0 & g0 & _ & _ & R0 & L). induction L as [|pi1 g1 pi2 g2 _ IH St]; [rewrite R0; easy|].
  destruct St as [pi g x J|pi g pi' g' _ _ R Sa Se].
  - assert (forall y, Acts pi g y -> Acts pi (with_row g x) y) as Up.
    { intros [w rp|w e]; [easy|]. intros (w0 & r & I & H). exists w0, r.
      split; [apply in_or_app; now left|exact H]. }
    intros y I. cbn [with_row reg_rows] in I. apply in_app_or in I.
    destruct I as [I|[<-|[]]]; [now apply Up, IH|]. destruct J as [_ J]. destruct x as [w rp|w e].
    + destruct J as (_ & T & _). split; [now apply (trustR_known pi g w)|now intros _].
    + destruct J as (w0 & r & I & Q & T & _). exists w0, r. split; [apply in_or_app; now left|].
      split; [exact Q|]. split; [exact (trustE_known _ _ _ _ _ _ T)|now intros _].
  - destruct Sa as (A1 & A2 & A & Sa & Na), Se as (E1 & E2 & E & Se & Ne).
    assert (forall k, ~ RevK pi' g' k -> ~ RevK pi g k) as Rv.
    { intros k V Q. apply V. exact (revk_grows pi pi' g g' A1 A2 E1 E2 A E Sa Se k Q). }
    intros x I. rewrite R in I. specialize (IH x I). destruct x as [w rp|w e].
    + destruct IH as [K T]. split; [exact (knownR_grows p pi pi' g A1 A2 A Sa rp _ K)|].
      intro V. apply (proj1 (trust_until_revoked p pi pi' g g' A1 A2 E1 E2 A E Sa Se Na Ne _));
        [exact I|]. split; [apply T, Rv, V|exact V].
    + destruct IH as (w0 & r & J & Q & K & T). exists w0, r. split; [now rewrite R|].
      split; [exact Q|].
      split; [exact (knownE_grows p pi pi' g g' A1 A2 E1 E2 A E Sa Se e r _ K)|]. intro V.
      apply (proj2 (trust_until_revoked p pi pi' g g' A1 A2 E1 E2 A E Sa Se Na Ne _)); [exact I|].
      split; [apply T, Rv, V|exact V].
Qed.
(* So every accepted negative report on a translation is an objection to it. *)
Corollary accepted_objection_acts pi g w rp : Published s Hash n p pi g -> In (RowR w rp) (reg_rows g) ->
  rc_verdict (rep_core rp) <> Accept ->
  Objection p pi g (rc_claim (rep_core rp)) (rc_tlang (rep_core rp)) w rp.
Proof.
  intros P I V. split; [now split|]. split; [exact V|]. exact (proj1 (accepted_rows_act pi g P _ I)).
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
  intros (P & O & F & Ok & _) St. destruct St as [pi g x [Fo J]|pi g pi' g' P' O' R _ _]; intro B.
  - split; [exact P|]. split; [exact O|]. cbn [with_row reg_rows]. split; [now apply pairs_snoc|].
    split; [|exact B]. intros y I. apply in_app_or in I. destruct I as [I|[<-|[]]]; [now apply Ok|].
    destruct x as [w rp|w e]; [destruct J as (A & [Sg _] & _); now split|].
    destruct J as (w0 & r & _ & _ & [Sg _] & _). exact Sg.
  - split; [exact P'|]. split; [exact O'|]. rewrite R. split; [exact F|]. now split.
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
(* The dates of an accepted Accept. *)
Lemma accepted_dates pi g : Published s Hash n p pi g -> forall w rp, In (RowR w rp) (reg_rows g) ->
  rc_verdict (rep_core rp) = Accept -> rc_iss (rep_core rp) <= w < rc_exp (rep_core rp).
Proof.
  intros (pi0 & g0 & _ & _ & R0 & L). induction L as [|pi1 g1 pi2 g2 _ IH St]; [rewrite R0; easy|].
  destruct St as [pi g x [_ J]|pi g pi' g' _ _ R _ _]; intros w rp I V.
  - cbn [with_row reg_rows] in I. apply in_app_or in I. destruct I as [I|[->|[]]]; [now apply IH|].
    destruct J as (_ & _ & D). exact (proj1 (D V)).
  - rewrite R in I. now apply IH.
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
Print Assumptions revisions_compose.
Print Assumptions later_pair_is_received.
Print Assumptions published_is_received.
Print Assumptions no_way_back.

(* A stronger form of OPEN of ../../E0B.md: a revision that a device accepts by S8 raises the decision
   only through a new row that is trusted at the gate. OPEN itself speaks about the kind of the new
   rows: it also holds when the new Accept or the new event has no force at all. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types GenericSpec InputSpec
  E0bReview CheckAuthority CheckForce CheckStatus E0bCodec CodecSpec E0bReach.
Import ListNotations.

(* A trusted Accept of the claim, or a trusted event on an objection with force. *)
Definition TrustedOpening (p : ReviewParams) (pi : Policy) (g : Registry) (d : Digest) (l : Lang)
    (x : Row) : Prop := match x with
  | RowR w a => rc_claim (rep_core a) = d /\ rc_verdict (rep_core a) = Accept /\ TrustR p pi g w a l
  | RowE w e => exists w0 r, Objection p pi g d l w0 r /\ ec_target (ev_core e) = repid r /\
      TrustE p pi g w e r l end.

Section NewRows.
Variables (p : ReviewParams) (pi : Policy) (ppid : PolicyId) (eds : list AuthEntry).
Variables (rows new : list Row) (d : Digest) (l : Lang).
Let g := mkRegistry ppid eds rows.
Let g' := mkRegistry ppid eds (rows ++ new).
Hypothesis none : forall x, In x new -> ~ TrustedOpening p pi g' d l x.

Lemma up y : In y (reg_rows g) -> In y (reg_rows g').
Proof. intro I. apply in_or_app. now left. Qed.
Lemma objection_up w r : Objection p pi g d l w r -> Objection p pi g' d l w r.
Proof. intros [[I D] H]. split; [split; [now apply up|exact D]|exact H]. Qed.
Lemma no_new_accept rp : AccOn p pi g' d l rp -> AccOn p pi g d l rp.
Proof.
  intros [w [[I D] [V [T [K O]]]]]. exists w. simpl in I. apply in_app_or in I.
  destruct I as [I|I]; [|exfalso; apply (none _ I); now split].
  split; [now split|]. split; [exact V|]. split; [exact T|]. split.
  - intros [w' [e [[J Q] H]]]. apply K. exists w', e. split; [split; [now apply up|exact Q]|exact H].
  - intros [w' [r [B H]]]. apply O. exists w', r. split; [now apply objection_up|exact H].
Qed.
Lemma no_lost_objection rp : NegOn p pi g d l rp -> NegOn p pi g' d l rp.
Proof.
  intros [[w O] N]. split; [exists w; now apply objection_up|].
  intros [w' [e [[J Q] [T C]]]]. simpl in J. apply in_app_or in J. destruct J as [J|J].
  - apply N. exists w', e. split; [now split|]. split; [exact T|].
    destruct C as [C|[a [C A]]]; [now left|right]. exists a. split; [exact C|now apply no_new_accept].
  - apply (none _ J). exists w, rp. split; [now apply objection_up|]. now split.
Qed.
End NewRows.

Theorem open_by_trust s Hash n p pi g pi' g' cc t t' st st' :
  ReceivedAfter s Hash n p pi g pi' g' -> reg_ppid g = policy_id pi -> t <= t' ->
  (forall new, reg_rows g' = reg_rows g ++ new -> forall x, In x new ->
     ~ TrustedOpening p pi' g' (rv_claim p cc) (cc_tlang cc) x) ->
  Status p pi (Some g) cc t st -> Status p pi' (Some g') cc t' st' -> Below st' st.
Proof.
  intros ((P' & _) & [new R] & (A1 & A2 & A & Sa & _) & (E1 & E2 & E & Se & _)) P L N.
  specialize (N new R). destruct g' as [ppid eds rows']. cbn [reg_rows reg_ppid reg_editors] in *.
  subst rows'. set (h := mkRegistry ppid eds (reg_rows g)).
  destruct (authority_never_opens p pi pi' g h A1 A2 E1 E2 eq_refl A E Sa Se (rv_claim p cc)
    (cc_tlang cc)) as [Ac Ne].
  apply status_never_rises; try easy; intros rp H.
  - apply Ac. exact (no_new_accept _ _ _ _ _ _ _ _ N _ H).
  - apply (no_lost_objection _ _ _ _ _ _ _ _ N). now apply Ne.
Qed.

(* The premise of OPEN implies the premise above, not the other way round: a new Accept by an unknown
   key is an opening row that no gate trusts. *)
Lemma trusted_is_opening p pi g d l x :
  TrustedOpening p pi g d l x -> Opening (reg_rows g) d x.
Proof.
  destruct x as [w a|w e]; [intros (D & V & _); now split|].
  intros (w0 & r & [[I D] [V _]] & Q & _). now exists w0, r.
Qed.
Example an_unsigned_accept_opens_nothing p pi ppid eds a w : (forall k b x, rv_sig_ok p k b x = false) ->
  rc_verdict (rep_core a) = Accept -> let g := mkRegistry ppid eds [RowR w a] in
  Opening (reg_rows g) (rc_claim (rep_core a)) (RowR w a) /\
  forall l, ~ TrustedOpening p pi g (rc_claim (rep_core a)) l (RowR w a).
Proof.
  intros S V g. split; [now split|]. intros l (_ & _ & [Ok _]). rewrite S in Ok. discriminate.
Qed.

Print Assumptions open_by_trust.
Print Assumptions trusted_is_opening.
Print Assumptions an_unsigned_accept_opens_nothing.

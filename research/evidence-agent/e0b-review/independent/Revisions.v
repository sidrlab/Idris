(* What the rules of ../../E0B.md for a device leave open: a revision with an error that a new
   installation has accepted, a body accepted twice, a row from the future. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types GenericSpec InputSpec
  E0bReview CheckAuthority CheckForce CheckStatus E0bCodec CodecSpec E0bReach.
Import ListNotations.

Section Address.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).

(* What S8 asks of a device without an earlier pair. *)
Definition ReceivedFirst (pi : Policy) (g : Registry) : Prop :=
  reg_ppid g = policy_id pi /\ forall x, In x (reg_rows g) -> RowOk s Hash n p x.

(* ---------- An entry lost by the issuer ---------- *)
(* (pi0, g0) is right. In (pi1, g1) the last entry b of the reviewers is lost. A new installation
   takes (pi1, g1), an old one refuses it. After that no pair at all suits both of them, so the
   issuer cannot correct the error for one group without leaving the other one without a registry. *)
Theorem lost_entry_parts_the_devices pi0 g0 pi1 g1 L b y :
  auth pi0 = L ++ [b] -> auth pi1 = L -> reg_rows g1 = reg_rows g0 ->
  In y (reg_rows g0) -> auth_from b <= row_w y ->
  ~ ReceivedAfter s Hash n p pi0 g0 pi1 g1 /\
  forall pi2 g2, ~ (ReceivedAfter s Hash n p pi0 g0 pi2 g2 /\ ReceivedAfter s Hash n p pi1 g1 pi2 g2).
Proof.
  intros E0 E1 R I W. split.
  - intros (_ & _ & (A1 & A2 & A & [F _] & _) & _). rewrite E0, E1 in *.
    pose proof (Forall2_length F) as K. pose proof (f_equal (@length AuthEntry) A) as K'.
    rewrite length_app in K. rewrite length_app in K'. cbn [length] in K. lia.
  - intros pi2 g2 [(_ & _ & (A1 & A2 & A & [F _] & _) & _) (_ & _ & (B1 & B2 & B & [G N] & _) & _)].
    rewrite E0 in F. rewrite E1 in G. rewrite R in N.
    apply Forall2_app_inv_l in F. destruct F as (X & Y & F1 & F2 & ->).
    inversion F2 as [|b0 b' M M' Q T]; subst. inversion T; subst.
    assert (B2 = b' :: A2) as Eq.
    { rewrite A in B. pose proof (Forall2_length F1) as K1. pose proof (Forall2_length G) as K2.
      rewrite <- app_assoc in B. cbn [app] in B. clear - B K1 K2.
      assert (length X = length B1) as K by congruence. clear K1 K2. revert B1 K B.
      induction X as [|a X IH]; intros [|b1 B1] K B; cbn in *; try discriminate; [now symmetry|].
      injection B as _ B. apply (IH B1); [lia|exact B]. }
    specialize (N b'). rewrite Eq in N. specialize (N (or_introl eq_refl) y I).
    destruct Q as (_ & _ & Fr & _). lia.
Qed.
(* The same for a row: once a new installation has a registry that does not start like the right one,
   no later registry starts like both. *)
Theorem another_row_parts_the_devices pi0 g0 pi1 g1 rows x y more0 more1 : x <> y ->
  reg_rows g0 = rows ++ x :: more0 -> reg_rows g1 = rows ++ y :: more1 ->
  forall pi2 g2, ~ (ReceivedAfter s Hash n p pi0 g0 pi2 g2 /\ ReceivedAfter s Hash n p pi1 g1 pi2 g2).
Proof.
  intros N E0 E1 pi2 g2 [(_ & [u U] & _) (_ & [v V] & _)]. rewrite E0 in U. rewrite E1 in V.
  rewrite U, <- !app_assoc in V. cbn [app] in V. apply app_inv_head in V. now injection V.
Qed.

(* ---------- A row from the future ---------- *)
(* The moments of the rows never go back, so one row with a wrong moment W moves the time scale of the
   registry for good: every later row, entry and Accept lives after W. *)
Theorem a_future_row_stays pi g pi' g' y : Later s Hash n p pi g pi' g' -> In y (reg_rows g) ->
  forall x, Joins s Hash n p pi' g' x -> row_w y <= row_w x /\
    match x with RowR w a => rc_verdict (rep_core a) = Accept -> row_w y < rc_exp (rep_core a)
    | RowE _ _ => True end.
Proof.
  intros L I x [O J].
  assert (In y (reg_rows g')) as I'.
  { clear - L I. induction L as [|pi' g' z _ IH _|pi' g' pi2 g2 A1 A2 E1 E2 _ IH _ R]; [exact I| |now rewrite R].
    apply in_or_app. now left. }
  specialize (O y I'). split; [exact O|]. destruct x as [w a|w e]; [|exact Logic.I].
  intro V. destruct J as (_ & _ & _ & _ & X). specialize (X V). cbn [row_w] in O. lia.
Qed.

(* ---------- One body twice ---------- *)
(* The issuer refuses a body that the registry has, a device does not look for it. *)
Theorem a_body_joins_once pi g w w' rp : In (RowR w rp) (reg_rows g) ->
  ~ Joins s Hash n p pi g (RowR w' rp).
Proof. intros I (_ & _ & N & _). exact (N w rp I eq_refl). Qed.
Theorem a_device_takes_it_again pi g w w' rp : ReceivedFirst pi g -> In (RowR w rp) (reg_rows g) ->
  ReceivedAfter s Hash n p pi g pi (with_row g (RowR w' rp)).
Proof.
  intros [P Ok] I. split; [split; [exact P|]|].
  - intros x J. cbn [with_row reg_rows] in J. apply in_app_or in J. destruct J as [J|[<-|[]]]; [now apply Ok|].
    exact (Ok _ I).
  - split; [now eexists|]. split; [exists (auth pi), []|exists (reg_editors g), []];
      rewrite app_nil_r; (split; [reflexivity|apply no_change]).
Qed.
End Address.

(* The author accepted at 2 and objected at 3, an editor withdrew the objection at 4. The same body of
   the Accept at the moment 5 brings Reviewed back, though the author has signed nothing new. *)
Section Replay.
Variables (p : ReviewParams) (d : Digest) (l : Lang) (k0 k5 : KeyId) (pr : ProtoId) (y : Digest).
Hypothesis signs : forall k b x, rv_sig_ok p k b x = true.
Definition he : ReviewerId := mkId 1.
Definition ed : ReviewerId := mkId 5.
Definition ent (who : ReviewerId) (k : KeyId) := mkAuthEntry who k pr Any 0 100 None.
Definition acc := mkReport (mkId 10) (mkReportCore d he pr k0 Accept 1 90 y) [].
Definition obj := mkReport (mkId 11) (mkReportCore d he pr k0 Reject 1 90 y) [].
Definition off := mkEvent (mkEventCore (mkId 11) Withdraw ed k5 1 y) [].
Definition pol := mkPolicy (mkId 1) 0 99 [] [] [] [] [] [ent he k0].
Definition regi (rows : list Row) := mkRegistry (mkId 1) [ent ed k5] rows.
Definition said := [RowR 2 acc; RowR 3 obj; RowE 4 off].
Lemma one_seat who k : grants [ent who k] who pr k = [ent who k].
Proof.
  unfold grants. cbn [filter]. destruct (holds_dec who pr k (ent who k)) as [_|H]; [reflexivity|].
  exfalso. apply H. now repeat split.
Qed.
Lemma nobody_revoked rows k : ~ RevK pol (regi rows) k.
Proof. intros [b [I [_ R]]]. cbn in I. now destruct I as [<-|[<-|[]]]. Qed.
Theorem the_author_has_left rp : ~ AccOn p pol (regi said) d l rp.
Proof.
  intros [w [[I _] [V [_ [_ O]]]]]. cbn in I.
  destruct I as [I|[I|[I|[]]]]; [|injection I as _ <-; discriminate V|discriminate I].
  injection I as <- <-. apply O. exists 3, obj. split.
  - split; [split; [cbn; tauto|reflexivity]|]. split; [discriminate|]. split; [apply signs|].
    exists (ent he k0). cbn [obj rep_core rc_reviewer rc_proto rc_key auth pol].
    split; [rewrite one_seat; now left|exact I].
  - split; [reflexivity|lia].
Qed.
Theorem the_same_body_brings_it_back : AccOn p pol (regi (said ++ [RowR 5 acc])) d l acc.
Proof.
  exists 5. split; [split; [cbn; tauto|reflexivity]|]. split; [reflexivity|]. split; [|split].
  - split; [apply signs|]. exists (ent he k0). cbn [acc rep_core rc_reviewer rc_proto rc_key auth pol].
    rewrite one_seat. split; [reflexivity|]. split; [exact Logic.I|]. split; [cbn; lia|apply nobody_revoked].
  - intros [w [e [[I E] _]]]. cbn in I. destruct I as [I|[I|[I|[I|[]]]]]; try discriminate I.
    injection I as _ <-. discriminate E.
  - intros [w [r [[[I _] [V _]] [_ L]]]]. cbn in I.
    destruct I as [I|[I|[I|[I|[]]]]]; try discriminate I; injection I as <- <-; [now apply V|lia|now apply V].
Qed.
End Replay.

Print Assumptions lost_entry_parts_the_devices.
Print Assumptions another_row_parts_the_devices.
Print Assumptions a_future_row_stays.
Print Assumptions a_body_joins_once.
Print Assumptions a_device_takes_it_again.
Print Assumptions the_author_has_left.
Print Assumptions the_same_body_brings_it_back.

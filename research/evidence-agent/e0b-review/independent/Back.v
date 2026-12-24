(* No state of the registry of ../../E0B.md is final. From any pair the issuer reaches by S7 and S8 a
   pair for which the translation is Reviewed: one new editor withdraws every objection and one new
   reviewer accepts the translation. Nothing is assumed about the pair (pi, g). *)
From Stdlib Require Import List Arith Lia FinFun.
From Idris Require Import Types PolicyTypes PolicySpec W2Types GenericSpec InputSpec ManifestRefl CodecSpec
  E0bReview E0bGate E0bCodec CheckForce CheckAuthority CheckStatus E0bReach.
Import ListNotations.

Section Back.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).
Variables (pi : Policy) (g : Registry) (cc : CC) (t : Time).
Local Abbreviation d := (rv_claim p cc).
Local Abbreviation rows := (reg_rows g).
(* The new people, their keys and signatures, the moment W and the end U. *)
Variables (id : PolicyId) (er rr : ReviewerId) (ek rk : KeyId) (pr : ProtoId) (y : Digest).
Variables (W U : Time) (sign : EventCore -> Bytes) (sg : Bytes).
Definition core_a : ReportCore := mkReportCore d rr pr rk Accept W U y.
Definition a : Report := mkReport (report_id s Hash n core_a) core_a sg.
Hypothesis after_all : After rows W.
Hypothesis W_U : W < U.
Hypothesis t_U : t < U.
Hypothesis new_entries : forall b, In b (auth pi ++ reg_editors g) -> auth_key b <> ek /\ auth_key b <> rk.
Hypothesis new_rows : forall x, In x rows -> row_key x <> ek /\ row_key x <> rk.
Hypothesis new_person : forall w r, In (RowR w r) rows -> rc_reviewer (rep_core r) <> rr.
Hypothesis new_address : (forall w r, In (RowR w r) rows -> repid r <> repid a) /\
  forall w e, In (RowE w e) rows -> ec_target (ev_core e) <> repid a.
Hypothesis editor_signs : forall c, ec_key c = ek -> rv_sig_ok p ek (BodyE c) (sign c) = true.
Hypothesis reviewer_signs : rv_sig_ok p rk (BodyR core_a) sg = true.

Definition seat (who : ReviewerId) (k : KeyId) (x : ProtoId) := mkAuthEntry who k x Any W U None.
(* The objections to the translation: their addresses and protocols, each once. *)
Definition against : list Report := flat_map (fun x => match x with
  | RowR _ r => if id_eq_dec (rc_claim (rep_core r)) d then
      match rc_verdict (rep_core r) with Accept => [] | _ => [r] end else []
  | RowE _ _ => [] end) rows.
Definition targets : list ReportId := nodup id_eq_dec (map repid against).
Definition protos : list ProtoId := nodup id_eq_dec (map (fun r => rc_proto (rep_core r)) against).
Definition eds : list AuthEntry := map (seat er ek) protos.
Definition pi' : Policy := reissue pi id (auth pi ++ [seat rr rk pr]).
Definition off (i : ReportId) : Event := let c := mkEventCore i Withdraw er ek W y in mkEvent c (sign c).
Definition reg (new : list Row) : Registry := mkRegistry id (reg_editors g ++ eds) (rows ++ new).
Definition answers (l : list ReportId) : list Row := map (fun i => RowE W (off i)) l.
Definition g' : Registry := reg (answers targets ++ [RowR W a]).

Lemma against_in r : In r against <-> exists w, In (RowR w r) rows /\ rc_claim (rep_core r) = d /\
  rc_verdict (rep_core r) <> Accept.
Proof.
  unfold against. rewrite in_flat_map. split.
  - intros [[w x|w e] [I J]]; [|destruct J].
    destruct (id_eq_dec _ _) as [E|]; [|destruct J].
    destruct (rc_verdict (rep_core x)) eqn:V; [destruct J| |]; destruct J as [<-|[]]; exists w; rewrite V; now split.
  - intros (w & I & E & V). exists (RowR w r). split; [exact I|].
    destruct (id_eq_dec _ _) as [_|N]; [|contradiction]. destruct (rc_verdict _); [easy|now left|now left].
Qed.
Lemma nothing_revoked k new : k = ek \/ k = rk -> ~ RevK pi' (reg new) k.
Proof.
  intros K [b [I [E R]]]. cbn [pi' reissue auth reg reg_editors] in I. rewrite !in_app_iff in I.
  assert (In b (auth pi ++ reg_editors g) -> False) as Old.
  { intro J. destruct (new_entries b J). destruct K; congruence. }
  destruct I as [[I|[<-|[]]]|[I|I]]; [apply Old, in_or_app; now left|now apply R|
    apply Old, in_or_app; now right|]. apply in_map_iff in I. destruct I as (x & <- & _). now apply R.
Qed.
Lemma no_old_grant L k who x : (forall b, In b L -> auth_key b <> k) -> grants L who x k = [].
Proof.
  intro N. destruct (grants L who x k) as [|b M] eqn:E; [reflexivity|]. exfalso.
  assert (In b (grants L who x k)) as I by (rewrite E; now left).
  apply in_grants in I. destruct I as [I (_ & _ & K)]. exact (N b I K).
Qed.
Lemma one_seat who k x l : NoDup l -> In x l -> grants (map (seat who k) l) who x k = [seat who k x].
Proof.
  intros D I. induction D as [|z l N D IH]; [destruct I|]. unfold grants in *. cbn [map filter].
  destruct (holds_dec who x k (seat who k z)) as [(_ & E & _)|H].
  - cbn in E. subst z. f_equal. fold (grants (map (seat who k) l) who x k).
    destruct (grants (map (seat who k) l) who x k) as [|b M] eqn:Q; [reflexivity|]. exfalso.
    assert (In b (grants (map (seat who k) l) who x k)) as J by (rewrite Q; now left).
    apply in_grants in J. destruct J as [J (_ & E & _)]. apply in_map_iff in J.
    destruct J as (z & <- & J). cbn in E. now subst z.
  - destruct I as [->|I]; [exfalso; apply H; now repeat split|]. now apply IH.
Qed.
Lemma grants_app L M who x k : grants (L ++ M) who x k = grants L who x k ++ grants M who x k.
Proof. apply filter_app. Qed.
Lemma editor_seat new r : In r against ->
  grants (reg_editors (reg new)) er (rc_proto (rep_core r)) ek = [seat er ek (rc_proto (rep_core r))].
Proof.
  intro I. cbn [reg reg_editors]. rewrite grants_app, no_old_grant.
  2: { intros b J. apply new_entries, in_or_app. now right. }
  apply one_seat; [apply NoDup_nodup|]. apply nodup_In. now apply (in_map (fun r => rc_proto (rep_core r))).
Qed.
Lemma reviewer_seat : grants (auth pi') rr pr rk = [seat rr rk pr].
Proof.
  cbn [pi' reissue auth]. rewrite grants_app, no_old_grant.
  2: { intros b J. apply new_entries, in_or_app. now left. }
  apply (one_seat rr rk pr [pr]); [constructor; [easy|constructor]|now left].
Qed.
Lemma in_window : auth_from (seat er ek pr) <= W < auth_until (seat er ek pr).
Proof. cbn. lia. Qed.

(* ---------- S7 and S8 ---------- *)
Lemma lists_change : reg_ppid (reg []) = policy_id pi' /\
  Extends rows (auth pi) (auth pi) [seat rr rk pr] /\ Extends rows (reg_editors g) (reg_editors g) eds /\
  NewTriples (auth pi) [seat rr rk pr] /\ NewTriples (reg_editors g) eds.
Proof.
  split; [reflexivity|]. split; [|split; [|split]].
  - split; [apply (proj1 (no_change rows (auth pi)))|]. now intros b [<-|[]].
  - split; [apply (proj1 (no_change rows (reg_editors g)))|]. intros b I. apply in_map_iff in I.
    now destruct I as (x & <- & _).
  - split; [constructor; [easy|constructor]|]. intros b [<-|[]]. apply no_old_grant.
    intros b J. apply new_entries, in_or_app. now left.
  - split.
    + unfold eds. rewrite map_map. apply Injective_map_NoDup; [|apply NoDup_nodup].
      intros x z E. now injection E.
    + intros b I. apply in_map_iff in I. destruct I as (x & <- & _). apply no_old_grant.
      intros b J. apply new_entries, in_or_app. now right.
Qed.
Lemma answers_join done todo : targets = done ++ todo -> Later s Hash n p pi g pi' (reg (answers done)) ->
  Later s Hash n p pi g pi' (reg (answers targets)).
Proof.
  revert done. induction todo as [|i todo IH]; intros done E L; [now rewrite E, app_nil_r|].
  apply (IH (done ++ [i])); [now rewrite <- app_assoc|].
  assert (reg (answers (done ++ [i])) = with_row (reg (answers done)) (RowE W (off i))) as ->.
  { unfold reg, with_row, answers. cbn [reg_ppid reg_editors reg_rows]. now rewrite map_app, app_assoc. }
  apply later_row; [exact L|].
  assert (NoDup targets) as ND by apply NoDup_nodup.
  assert (In i targets) as I by (rewrite E; apply in_or_app; right; now left).
  apply nodup_In, in_map_iff in I. destruct I as (r & Q & A).
  pose proof (proj1 (against_in r) A) as (w0 & J & _).
  split.
  { intros z Z. cbn [reg reg_rows] in Z. apply in_app_or in Z. destruct Z as [Z|Z].
    - pose proof (after_all z Z). cbn. lia.
    - apply in_map_iff in Z. now destruct Z as (j & <- & _). }
  split; [now apply editor_signs|]. split.
  { intros w' e' Z X. cbn [reg reg_rows] in Z. apply in_app_or in Z. destruct Z as [Z|Z].
    - apply (proj1 (new_rows _ Z)). cbn [row_key]. now rewrite X.
    - apply in_map_iff in Z. destruct Z as (j & F & Z). injection F as _ <-. injection X as ->.
      rewrite E in ND. apply NoDup_remove_2 in ND. apply ND, in_or_app. now left. }
  exists w0, r. split; [apply in_or_app; now left|]. split; [exact Q|]. split; [|exact I].
  exists (reg_editors (reg (answers done))). split; [now right|].
  exists (seat er ek (rc_proto (rep_core r))). split; [now apply editor_seat|]. split; [apply in_window|].
  apply nothing_revoked. now left.
Qed.
Theorem it_is_published_later : Later s Hash n p pi g pi' g'.
Proof.
  assert (g' = with_row (reg (answers targets)) (RowR W a)) as ->.
  { unfold g', reg, with_row. cbn [reg_ppid reg_editors reg_rows]. now rewrite app_assoc. }
  destruct lists_change as (P & Sa & Se & Na & Ne).
  apply later_row; [apply (answers_join [] targets eq_refl)|].
  - eapply later_lists; [apply the_same|exact P|cbn; now rewrite app_nil_r|reflexivity|reflexivity|
      exact Sa|exact Se|exact Na|exact Ne].
  - split.
    { intros z Z. cbn [reg reg_rows] in Z. apply in_app_or in Z. destruct Z as [Z|Z].
      - pose proof (after_all z Z). cbn. lia.
      - apply in_map_iff in Z. now destruct Z as (j & <- & _). }
    split; [exact reviewer_signs|]. split.
    { intros w' r' Z X. cbn [reg reg_rows] in Z. apply in_app_or in Z. destruct Z as [Z|Z].
      - apply (proj2 (new_rows _ Z)). cbn [row_key]. now rewrite X.
      - apply in_map_iff in Z. destruct Z as (j & F & _). discriminate F. }
    split; [reflexivity|]. split; [|intros _; cbn; lia].
    exists (seat rr rk pr). split; [exact reviewer_seat|]. split; [cbn; lia|].
    apply nothing_revoked. now right.
Qed.

(* ---------- The decision ---------- *)
Lemma rows_of x : In x (reg_rows g') -> In x rows \/ (exists i, In i targets /\ x = RowE W (off i)) \/ x = RowR W a.
Proof.
  cbn [g' reg reg_rows]. rewrite !in_app_iff. intros [I|[I|[I|[]]]]; [now left| |now right; right].
  apply in_map_iff in I. destruct I as (i & <- & I). right. left. now exists i.
Qed.
Lemma nothing_against r : ~ Neg p pi' cc g' r.
Proof.
  intros [[w [[I C] [V _]]] N]. apply N. clear N.
  apply rows_of in I. destruct I as [I|[(i & _ & E)|E]]; [|discriminate E|injection E as _ ->; easy].
  assert (In r against) as A by (apply against_in; now exists w).
  exists W, (off (repid r)). split; [split; [|reflexivity]|].
  - cbn [g' reg reg_rows]. rewrite !in_app_iff. right. left. apply (in_map (fun i => RowE W (off i))).
    apply nodup_In. now apply in_map.
  - split; [|now left]. split; [now apply editor_signs|]. exists (reg_editors g'). split; [now right|].
    exists (seat er ek (rc_proto (rep_core r))). split; [now apply editor_seat|]. split; [exact Logic.I|].
    split; [apply in_window|]. apply nothing_revoked. now left.
Qed.
Lemma the_accept_is_on : ValidAcc p pi' cc t g' a.
Proof.
  split; [|exact t_U]. exists W. split; [split; [|reflexivity]|].
  { cbn [g' reg reg_rows]. rewrite !in_app_iff. right. right. now left. }
  split; [reflexivity|]. split; [|split].
  - split; [exact reviewer_signs|]. exists (seat rr rk pr). split; [exact reviewer_seat|].
    split; [exact I|]. split; [cbn; lia|]. apply nothing_revoked. now right.
  - intros (w & e & [J E] & _). apply rows_of in J. destruct J as [J|[(i & J & Q)|Q]]; [| |discriminate Q].
    + exact (proj2 new_address w e J E).
    + injection Q as _ ->. cbn in E. subst i. apply nodup_In, in_map_iff in J. destruct J as (r & Q & A).
      apply against_in in A. destruct A as (w0 & A & _). exact (proj1 new_address w0 r A Q).
  - intros (w & r & [[J _] [V _]] & Q & _). apply rows_of in J.
    destruct J as [J|[(i & _ & X)|X]]; [exact (new_person w r J Q)|discriminate X|].
    injection X as _ ->. now apply V.
Qed.
Theorem the_translation_is_reviewed_again : Later s Hash n p pi g pi' g' /\
  exists V, Status p pi' (Some g') cc t (Admitted_as (Reviewed V)) /\ In (pr, repid a) V.
Proof.
  split; [exact it_is_published_later|]. destruct (one_branch p pi' (Some g') cc t) as (st & S & _).
  assert (Has pi' (Some g') g') as Hg by now split.
  destruct st as [[]|[|V]].
  - exfalso. apply S. now exists g'.
  - exfalso. destruct S as (h & Hh & r & N). rewrite (has_one _ _ _ _ Hh Hg) in N. exact (nothing_against r N).
  - exfalso. destruct S as (h & Hh & _ & N). apply N. rewrite (has_one _ _ _ _ Hh Hg). exists a.
    exact the_accept_is_on.
  - exists V. split; [exact S|]. destruct S as (h & Hh & _ & _ & _ & M). apply M.
    rewrite (has_one _ _ _ _ Hh Hg). exists a. split; [exact the_accept_is_on|reflexivity].
Qed.
End Back.
Print Assumptions the_translation_is_reviewed_again.

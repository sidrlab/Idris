(* W9. The laws of the readers of CodecTypesAlgB for every type of CodecSpecB and every label. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types W2Types CodecSpec CodecAlg CodecTypesAlg CodecRefl CodecTextRefl
  CodecTypesRefl ReviewSpec AdmissibleB CodecSpecB CodecTypesAlgB.
From Idris Require ManifestRefl.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope reader_scope.
Local Opaque Nat.pow.

(* ---------- Tactics for sums and records, as in CodecTypesRefl ---------- *)
Local Ltac cases n :=
  repeat (destruct n as [|n];
          [let H := fresh in intro H; injection H as <-; reflexivity|]);
  now destruct n.
Local Ltac rd H := unfold pOn; rewrite H; cbn [bind]; unfold pRet; reflexivity.
Local Ltac inv := match goal with
  | H : pOn _ ?p ?b = Some _ |- _ =>
      unfold pOn in H; destruct (p b) as [[? ?]|] eqn:E; [|discriminate];
      cbn [bind] in H; unfold pRet in H; injection H as <- <-
  | H : pRet _ _ = Some _ |- _ => unfold pRet in H; injection H as <- <-
  end.
Local Ltac places n :=
  repeat (destruct n as [|n];
          [let H := fresh in intro H; injection H as <-; intro|]);
  try (now destruct n).
Local Ltac done K := split; [reflexivity|split; [exact K|reflexivity]].
Local Ltac tup :=
  let t := fresh in intro t;
  repeat match goal with x : (_ * _)%type |- _ => destruct x end; reflexivity.
Local Ltac row :=
  unfold fRow; apply laws_on; [now intros []|tup|]; cbn [kinds tuple follow field].
Local Ltac fields := repeat match goal with
  | |- Laws _ (fPair _ _) _ => apply laws_pair
  | |- Laws _ (fOption _) _ => apply laws_option
  | |- Laws _ (fList _) _ => apply laws_list
  | |- Laws _ sid _ => apply laws_sid
  | |- Laws _ (did _) _ => apply laws_did
  | |- Laws _ u64 _ => apply laws_u64
  | |- Laws _ fText _ => apply laws_text
  | |- Laws _ fBytes _ => apply laws_bytes
  | |- Laws _ fSeg _ => apply laws_seg
  | |- Laws _ (fAuthEntry _) _ => apply laws_auth
  end.

(* ---------- Sums without parameters of σ ---------- *)
Lemma pair_ltb_ref x y : PairLt x y <-> pair_ltb x y = true.
Proof.
  unfold PairLt, pair_ltb. rewrite orb_true_iff, andb_true_iff, !Nat.ltb_lt.
  now rewrite (ManifestRefl.id_eqb_spec _ (fst x) (fst y)).
Qed.
Section Laws.
Variables (P : Prop) (s : Scheme).
Lemma laws_verdict : Laws P fVerdict pVerdict.
Proof. apply laws_enum; [cbn; lia|now intros []|intros n v; cbn; cases n]. Qed.
(* The number of a reason of E0a. *)
Definition reason_no (w : Reason) : nat := match w with
  | malformed_unit => 0 | invalid_snapshot => 1 | invalid_policy => 2 | stale_policy => 3
  | invalid_context => 4 | invalid_unit => 5 | missing_entry => 6 | evidence_revoked => 7
  | bad_span => 8 | unverified_boundary => 9 | context_mismatch => 10 | permission_denied => 11
  | permission_unknown => 12 | permission_revoked => 13 | unverified_page => 14
  | unsupported_type => 15 | missing_basis => 16 | missing_payload => 17 | missing_record => 18
  | ambiguous_payload => 19 | ambiguous_record => 20 | malformed_payload => 21
  | malformed_response => 22 | bad_segmentation => 23 | record_mismatch => 24
  | invalid_record => 25 end.
(* The laws depend only on the bytes and on Enc. *)
Lemma laws_ext {A} (F G : Format A) q : (forall v, enc F v = enc G v) ->
  (forall v, Enc F v <-> Enc G v) -> Laws P G q -> Laws P F q.
Proof.
  intros E N [H K]. split.
  - intros X v r V. rewrite E. now apply (H X), N.
  - intros b v r B. destruct (K _ _ _ B) as [V W]. split; [now apply N|now rewrite E].
Qed.
Lemma laws_reason_b : Laws P fReasonB pReasonB.
Proof.
  apply (laws_ext _ (fSum (fun v => con0 match v with Known_a w => reason_no w
    | By_review review_unavailable => 26 | By_review review_negative => 27 end)));
    [intros [[]|[]]; reflexivity|intros [[]|[]]; cbn; tauto|].
  apply (laws_enum P (fun v => match v with Known_a w => reason_no w
    | By_review review_unavailable => 26 | By_review review_negative => 27 end)).
  - cbn; lia.
  - now intros [[]|[]].
  - intros n v; cbn; cases n.
Qed.

(* ---------- Reports, events, the registry ---------- *)
Lemma laws_cc : Laws P (fCC s) (pCC s).
Proof. row. fields. Qed.
Lemma laws_report_core : Laws P (fReportCore s) (pReportCore s).
Proof. row. fields. exact laws_verdict. Qed.
Lemma laws_report : Laws P (fReport s) (pReport s).
Proof. row. fields. exact laws_report_core. Qed.
Lemma laws_action : Laws P (fAction s) (pAction s).
Proof.
  destruct (laws_did P s ReportTag) as [D1 D2]. apply laws_alt.
  - intros HP [|n] r K; (split; [lia|]).
    + exists (pRet Withdraw). now split.
    + eexists. split; [reflexivity|]. rd (D1 HP n r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + now repeat split.
    + apply D2 in E as [K ->]. done K.
Qed.
Lemma laws_event_core : Laws P (fEventCore s) (pEventCore s).
Proof. row. fields. exact laws_action. Qed.
Lemma laws_event : Laws P (fEvent s) (pEvent s).
Proof. row. fields. exact laws_event_core. Qed.
Lemma laws_reg_row : Laws P (fRegRow s) (pRegRow s).
Proof.
  assert (Laws P (u64 ** fReport s)%format (pU64 ** pReport s)) as [R1 R2]
    by (apply laws_pair; [apply laws_u64|exact laws_report]).
  assert (Laws P (u64 ** fEvent s)%format (pU64 ** pEvent s)) as [E1 E2]
    by (apply laws_pair; [apply laws_u64|exact laws_event]).
  apply laws_alt.
  - intros HP [w rp|w e] r K; (split; [lia|]); (eexists; split; [reflexivity|]).
    + rd (R1 HP (w, rp) r K).
    + rd (E1 HP (w, e) r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + apply R2 in E as [K ->]. destruct p as [w rp]. done K.
    + apply E2 in E as [K ->]. destruct p as [w e]. done K.
Qed.
Lemma laws_registry : Laws P (fRegistry s) (pRegistry s).
Proof. row. fields. exact laws_reg_row. Qed.

(* ---------- Output ---------- *)
Lemma laws_tst_b : Laws P (fTStB s) (pTStB s).
Proof.
  assert (Laws P (fSet PairLt (did s ** did s)%format)
    (pSet pair_ltb (pDid s ** pDid s))) as [V1 V2]
    by (apply laws_set; [exact pair_ltb_ref|apply laws_pair; fields]).
  apply laws_alt.
  - intros HP [|V] r K; (split; [lia|]).
    + exists (pRet Unreviewed_b). now split.
    + eexists. split; [reflexivity|]. rd (V1 HP V r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + now repeat split.
    + apply V2 in E as [K ->]. done K.
Qed.
Lemma laws_trans_b : Laws P (fTransOutB s) (pTransOutB s).
Proof. row. fields. exact laws_tst_b. Qed.
Lemma laws_decision_b : Laws P (fDecisionB s) (pDecisionB s).
Proof.
  destruct (laws_quote P s) as [Q1 Q2], laws_trans_b as [T1 T2], laws_reason_b as [R1 R2].
  apply laws_alt.
  - intros HP [q|t|w] r K; (split; [lia|]); (eexists; split; [reflexivity|]).
    + rd (Q1 HP q r K).
    + rd (T1 HP t r K).
    + rd (R1 HP w r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + apply Q2 in E as [K ->]. done K.
    + apply T2 in E as [K ->]. done K.
    + apply R2 in E as [K ->]. done K.
Qed.
Lemma laws_item_b : Laws P (fItemB s) (pItemB s).
Proof. row. fields; [apply laws_kind|exact laws_decision_b]. Qed.
Lemma laws_unit_b : Laws P (fUnitB s) (pUnitB s).
Proof.
  assert (Laws P (fHeader s ** fList (fItemB s))%format (pHeader s ** pList (pItemB s))) as [V1 V2]
    by (apply laws_pair; [apply laws_header|apply laws_list; exact laws_item_b]).
  destruct laws_reason_b as [R1 R2]. apply laws_alt.
  - intros HP [h l|w] r K; (split; [lia|]); (eexists; split; [reflexivity|]).
    + rd (V1 HP (h, l) r K).
    + rd (R1 HP w r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + apply V2 in E as [K ->]. destruct p as [h l]. done K.
    + apply R2 in E as [K ->]. done K.
Qed.

(* ---------- Every label, every type ---------- *)
Theorem laws_label_b m : Laws P (labelB_fmt s m) (labelB_prs s m).
Proof.
  destruct m as [m| | | | | |]; [|exact laws_cc|exact laws_report_core|exact laws_event_core|
    apply laws_text|apply laws_bytes|exact laws_registry].
  destruct m; try (apply (laws_label s P)); [exact laws_trans_b|exact laws_unit_b|].
  apply (laws_pair P u64); [apply laws_u64|]. apply laws_option, laws_option. exact laws_registry.
Qed.
(* No condition on ℓ: none of these types has the frame of an item. *)
Theorem laws_all_b t : Laws P (fmtB s t) (prsB s t).
Proof.
  destruct t; [exact laws_cc|exact laws_report_core|exact laws_report|exact laws_event_core|
    exact laws_event|exact laws_registry|exact laws_verdict|exact laws_action|exact laws_reg_row|
    exact laws_tst_b|exact laws_reason_b|exact laws_trans_b|exact laws_decision_b|exact laws_item_b|
    exact laws_unit_b|apply laws_label_b].
Qed.
End Laws.

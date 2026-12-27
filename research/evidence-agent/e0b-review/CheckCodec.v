(* The laws of the bytes of the E0b types, the bytes of the E0a values, and the encodability of the
   output of gate_b. Over the accepted combinators and laws of W11. Not a result of W9. *)
From Stdlib Require Import String List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec TextSpec GenericSpec
  CodecSpec CodecAlg CodecTypesAlg CodecRefl CodecTextRefl CodecTypesRefl TheoremsCodec TheoremsObj
  TheoremsEnc TheoremsEncQ TheoremsEncT OrderInstances GenericRefl ManifestAlg GateA
  E0bReview E0bGate CheckForce CheckStatus CheckGate CheckChange E0bCodec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope reader_scope.
Local Opaque Nat.pow.

(* ---------- Readers ---------- *)
Definition all_reason_b : list ReasonB :=
  map Known_a all_reason ++ [By_review review_unavailable; By_review review_negative].
Definition pVerdict : parser Verdict := pEnum [Accept; Reject; Contested].
Definition pReasonB : parser ReasonB := pEnum all_reason_b.
Definition pair_ltb (x y : ProtoId * ReportId) : bool :=
  (id_nat (fst x) <? id_nat (fst y)) || (id_eqb (fst x) (fst y) && (id_nat (snd x) <? id_nat (snd y))).
Section Readers.
Variable s : Scheme.
Definition pCC : parser CC :=
  pOn (fun '(r, (a, (n, (x, (l, (g, (pr, (m, gl)))))))) => mkCC r a n x l g pr m gl)
    (pDid s ** pU64 ** pU64 ** pText ** pSid ** pList pSeg ** pSid ** pSid ** pOption (pDid s)).
Definition pReportCore : parser ReportCore :=
  pOn (fun '(c, (l, (r, (p, (k, (v, (i, (x, w)))))))) => mkReportCore c l r p k v i x w)
    (pDid s ** pSid ** pSid ** pDid s ** pDid s ** pVerdict ** pU64 ** pU64 ** pDid s).
Definition pReport : parser Report :=
  pOn (fun '(i, (c, g)) => mkReport i c g) (pDid s ** pReportCore ** pBytes).
Definition pAction : parser Action := pAlt [pRet Withdraw; pOn Supersede (pDid s)].
Definition pEventCore : parser EventCore :=
  pOn (fun '(t, (a, (w, (k, (i, y))))) => mkEventCore t a w k i y)
    (pDid s ** pAction ** pSid ** pDid s ** pU64 ** pDid s).
Definition pEvent : parser Event := pOn (fun '(c, g) => mkEvent c g) (pEventCore ** pBytes).
Definition pRowOf : parser Row :=
  pAlt [pOn (fun '(w, r) => RowR w r) (pU64 ** pReport); pOn (fun '(w, e) => RowE w e) (pU64 ** pEvent)].
Definition pRegistry : parser Registry :=
  pOn (fun '(p, (e, r)) => mkRegistry p e r) (pDid s ** pList (pAuthEntry s) ** pList pRowOf).
Definition pTStB : parser TStB :=
  pAlt [pRet Unreviewed_b; pOn Reviewed (pSet pair_ltb (pDid s ** pDid s))].
Definition pTransOutB : parser TransOutB :=
  pOn (fun '(p, (q, (r, (a, (n, (l, (g, (st, (i, (pr, (m, (gl, v)))))))))))) =>
         mkTransB p q r a n l g st i pr m gl v)
    (pSid ** pSid ** pDid s ** pU64 ** pU64 ** pSid ** pList pSeg ** pTStB ** pDid s ** pSid **
     pSid ** pOption (pDid s) ** pU64).
Definition pDecisionB : parser DecisionB :=
  pAlt [pOn DQb (pQuoteOut s); pOn DTb pTransOutB; pOn DWb pReasonB].
Definition pItemB : parser ItemB := pOn (fun '(p, (k, d)) => mkItemB p k d) (pSid ** pKind ** pDecisionB).
Definition pUnitB : parser UnitB :=
  pAlt [pOn (fun '(h, l) => UnitOkB h l) (pHeader s ** pList pItemB); pOn UnitWB pReasonB].
Definition labelB_prs (m : LabelB) : parser (LabelTyB m) :=
  match m return parser (LabelTyB m) with
  | Old m => match m return parser (LabelTyB (Old m)) with
    | LTranslation => pTransOutB
    | LUnit => pUnitB
    | LInputRv => pU64 ** pOption (pOption pRegistry)
    | LEntry => label_prs s LEntry | LAnchor => label_prs s LAnchor
    | LManifest => label_prs s LManifest | LPolicy => label_prs s LPolicy
    | LPepRecord => label_prs s LPepRecord | LSkeleton => label_prs s LSkeleton
    | LTPayload => label_prs s LTPayload | LQuote => label_prs s LQuote
    | LInputO => label_prs s LInputO | LInputH => label_prs s LInputH
    | LPepSource => label_prs s LPepSource end
  | LClaim => pCC | LReport => pReportCore | LEvent => pEventCore | LNote => pText
  | LKey => pBytes | LRegistry => pRegistry end.
End Readers.

(* ---------- Laws ---------- *)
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
Lemma pair_ltb_ref x y : PairLt x y <-> pair_ltb x y = true.
Proof.
  unfold PairLt, pair_ltb. rewrite orb_true_iff, andb_true_iff, !Nat.ltb_lt.
  now rewrite (ManifestRefl.id_eqb_spec _ (fst x) (fst y)).
Qed.
Section Laws.
Variables (P : Prop) (s : Scheme).
Lemma laws_verdict : Laws P fVerdict pVerdict.
Proof. apply laws_enum; [cbn; lia|now intros []|intros n v; cbn; cases n]. Qed.
Lemma laws_reason_b : Laws P fReasonB pReasonB.
Proof.
  apply (laws_enum P (fun v => match v with Known_a w => reason_no w
    | By_review review_unavailable => 26 | By_review review_negative => 27 end)).
  - cbn; lia.
  - now intros [[]|[]].
  - intros n v; cbn; cases n.
Qed.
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
Lemma laws_row_of : Laws P (fRowOf s) (pRowOf s).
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
Proof. row. fields. exact laws_row_of. Qed.
Lemma laws_tst_b : Laws P (fTStB s) (pTStB s).
Proof.
  assert (Laws P (fSet PairLt (did s ** did s)%format) (pSet pair_ltb (pDid s ** pDid s))) as [V1 V2]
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
(* C1–C3 under every label of E0b: the reader gives back the value, reads nothing else, and the
   encoding of one value never starts another one. *)
Theorem laws_label_b m : Laws P (labelB_fmt s m) (labelB_prs s m).
Proof.
  destruct m as [m| | | | | |]; [|exact laws_cc|exact laws_report_core|exact laws_event_core|
    apply laws_text|apply laws_bytes|exact laws_registry].
  destruct m; try (apply (laws_label s P)); [exact laws_trans_b|exact laws_unit_b|].
  apply (laws_pair P u64); [apply laws_u64|]. apply laws_option, laws_option. exact laws_registry.
Qed.
End Laws.
Theorem C123_b s m : let d := dec (labelB_prs s m) in
  C1 (labelB_fmt s m) d /\ C2 (labelB_fmt s m) d /\ C3 (labelB_fmt s m).
Proof.
  destruct (laws_label_b True s m) as [H1 H2]. split; [exact (dec_c1 _ _ (H1 I))|].
  split; [exact (dec_c2 _ _ H2)|]. exact (laws_c3 _ _ (conj H1 H2)).
Qed.

(* ---------- Labels, C4 ---------- *)
Definition new_labels : list LabelB := [LClaim; LReport; LEvent; LNote; LKey; LRegistry].
Definition all_labels_b : list LabelB := map Old all_labels ++ new_labels.
(* The labels of the scheme that stay without a type. *)
Definition still_reserved : list string :=
  ["idris:e0:pep-exec"; "idris:e0:input-X"; "idris:e0:request"; "idris:e0:signed-unit";
   "idris:e0:ext-id"]%string.
Theorem labels_b_distinct : (forall m, In m all_labels_b) /\ length all_labels_b = 20 /\
  NoDup (map labelB_ds all_labels_b ++ still_reserved) /\
  (forall ds, In ds reserved_labels -> In ds (map labelB_ds new_labels ++ still_reserved)).
Proof.
  split; [intros [[]| | | | | |]; cbn; tauto|]. split; [reflexivity|]. split.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. intuition.
Qed.
Lemma labelB_inj m m' : labelB_ds m = labelB_ds m' -> m = m'.
Proof.
  destruct m as [m| | | | | |], m' as [m'| | | | | |]; cbn [labelB_ds]; intro H;
    try reflexivity; try discriminate H; try (destruct m; discriminate H);
    try (destruct m'; discriminate H).
  now rewrite (label_ds_inj m m' H).
Qed.
Theorem C4_b s n : C4_for labelB_ds LabelTyB (labelB_fmt s) n.
Proof.
  apply C4_any_holds; [exact labelB_inj| |intro m; exact (proj2 (proj2 (C123_b s m)))].
  assert (forall m, length (ascii_bytes (labelB_ds m)) <= 32) as L
    by (intros [[]| | | | | |]; apply Nat.leb_le; reflexivity).
  intro m. exact (small_u64 _ (L m)).
Qed.

(* ---------- The values of E0a keep their bytes ---------- *)
Lemma old_trans s tr :
  enc (fTransOutB s) (with_status tr (iota_st (tr_st tr)) (tr_vu tr)) = enc (fTransOut s) tr /\
  (Enc (fTransOutB s) (with_status tr (iota_st (tr_st tr)) (tr_vu tr)) <-> Enc (fTransOut s) tr).
Proof. now destruct tr as [? ? ? ? ? ? ? [] ? ? ? ? ?]. Qed.
Lemma old_reason w : enc fReasonB (Known_a w) = enc fReason w /\ (Enc fReasonB (Known_a w) <-> Enc fReason w).
Proof. now destruct w. Qed.
Lemma old_decision s d : enc (fDecisionB s) (iota_dec d) = enc (fDecision s) d /\
  (Enc (fDecisionB s) (iota_dec d) <-> Enc (fDecision s) d).
Proof.
  destruct d as [q|tr|w]; cbn [iota_dec enc Enc fDecisionB fDecision fSum]; [now split| |].
  - destruct (old_trans s tr) as [-> E]. now split.
  - destruct (old_reason w) as [-> E]. now split.
Qed.
Theorem E0a_keeps_its_bytes s U : enc (fUnitB s) (iota U) = enc (fUnit s) U /\
  (Enc (fUnitB s) (iota U) <-> Enc (fUnit s) U).
Proof.
  destruct U as [h items|w]; cbn [iota enc Enc fUnitB fUnit fSum].
  2: { destruct (old_reason w) as [-> E]. now split. }
  set (f := fun x => mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x))).
  change (on_items iota_dec items) with (map f items).
  assert (forall x, enc (fItemB s) (f x) = enc (fItem s) x /\ (Enc (fItemB s) (f x) <-> Enc (fItem s) x)) as X.
  { intros [p k d]. destruct (old_decision s d) as [B E].
    change (enc sid p ++ enc fKind k ++ enc (fDecisionB s) (iota_dec d) =
      enc sid p ++ enc fKind k ++ enc (fDecision s) d /\
      ((Enc sid p /\ Enc fKind k /\ Enc (fDecisionB s) (iota_dec d)) <->
       (Enc sid p /\ Enc fKind k /\ Enc (fDecision s) d))).
    rewrite B, E. now split. }
  assert (Forall (Enc (fItemB s)) (map f items) <-> Forall (Enc (fItem s)) items) as F.
  { rewrite Forall_map. split; apply Forall_impl; intro x; apply (proj2 (X x)). }
  assert (length (map f items) = length items) as L by apply length_map.
  split.
  - cbn [fPair fList enc fst snd]. rewrite L, map_map. do 4 f_equal. apply map_ext.
    intro x. apply (proj1 (X x)).
  - change ((Enc (fHeader s) h /\ bounded (length (map f items)) /\ Forall (Enc (fItemB s)) (map f items))
      <-> (Enc (fHeader s) h /\ bounded (length items) /\ Forall (Enc (fItem s)) items)).
    now rewrite L, F.
Qed.
Theorem old_input_Rv_keeps_its_bytes s n :
  enc (labelB_fmt s (Old LInputRv)) (n, None) = enc (label_fmt s LInputRv) (n, None).
Proof. reflexivity. Qed.
Theorem old_labels_keep_their_types s : (forall m, labelB_ds (Old m) = label_ds m) /\
  forall m, m <> LTranslation -> m <> LUnit -> m <> LInputRv ->
    existT Format _ (labelB_fmt s (Old m)) = existT Format _ (label_fmt s m).
Proof. split; [reflexivity|]. now intros []. Qed.

(* ---------- ENC_b ---------- *)
Lemma report_enc s g w rp : Enc (fRegistry s) g -> In (RowR w rp) (reg_rows g) -> Enc (fReport s) rp.
Proof.
  intros (_ & _ & _ & F) I. rewrite Forall_forall in F. exact (proj2 (F _ I)).
Qed.
Lemma pairs_nodup V : StrictlySorted PairLt V -> NoDup V.
Proof.
  intro H. apply (adjacent_strong PairLt (order_trans _ PairOrder)) in H.
  induction H as [|a l F S IH]; constructor; [|exact IH].
  intro I. rewrite Forall_forall in F. exact (order_irrefl _ PairOrder a (F a I)).
Qed.
Lemma status_enc p pi s g cc t st : Enc (fRegistry s) g ->
  Status p pi (Some g) cc t (Admitted_as st) -> Enc (fTStB s) st.
Proof.
  intros K S. destruct st as [|V]; [exact I|]. destruct S as [g' [[E _] [_ [_ [So In']]]]].
  injection E as <-.
  assert (forall x, In x V -> exists w rp, In (RowR w rp) (reg_rows g) /\ x = entry_of rp) as Src.
  { intros x I. apply In' in I. destruct I as [rp [[[w [[I _] _]] _] ->]]. now exists w, rp. }
  assert (length V <= length (reg_rows g)) as L.
  { set (f := fun x => match x with RowR _ rp => entry_of rp | RowE _ _ => (mkId 0, mkId 0) end).
    rewrite <- (length_map f (reg_rows g)). apply NoDup_incl_length; [now apply pairs_nodup|].
    intros x I. destruct (Src x I) as (w & rp & J & ->). exact (in_map f _ _ J). }
  assert (bounded (length (reg_rows g))) as B by (destruct K as (_ & _ & B & _); exact B).
  split; [split; [exact (le_u64 _ _ L B)|]|exact So].
  apply Forall_forall. intros x I. destruct (Src x I) as (w & rp & J & ->).
  destruct (report_enc s g w rp K J) as (R1 & (_ & _ & _ & R2 & _) & _). now split.
Qed.
(* A review never leaves Enc. No condition on claim: it does not enter the output. *)
Lemma review_enc p pi rv t s U : Enc (fUnit s) U ->
  match rv with Some g => Enc (fRegistry s) g | None => True end ->
  Enc (fUnitB s) (review p pi rv t U).
Proof.
  intros K Kr. destruct U as [h items|w]; [|exact (proj2 (proj2 (old_reason w)) K)].
  destruct K as [Kh [L F]]. split; [exact Kh|]. cbn [snd]. split.
  - refine (eq_ind _ bounded L _ _). symmetry. apply length_map.
  - apply Forall_forall. intros y I. apply in_map_iff in I. destruct I as [x [<- I]].
    rewrite Forall_forall in F. destruct (F x I) as (F1 & F2 & F3).
    split; [exact F1|]. split; [exact F2|]. cbn [ib_dec]. revert F3.
    change (Enc (fDecision s) (item_dec x) ->
      Enc (fDecisionB s) (review_dec p pi rv t items (item_dec x))).
    destruct (item_dec x) as [q|tr|w]; cbn [review_dec]; [now intro| |now destruct w].
    destruct (basis_in items (tr_qref tr)) as [q|]; [|now intro].
    destruct (st_b p pi rv (cc_of q tr) t) as [[]|st] eqn:S; [now intro|now intro|].
    intros (T1 & T2 & T3 & T4 & T5 & T6 & T7 & _ & T9 & T10 & T11 & T12 & T13).
    symmetry in S. apply status_ref in S. destruct rv as [g|]; [|destruct st; destruct S as [? [[? _] _]]; easy].
    pose proof (status_enc p pi s g _ t st Kr S) as T8.
    pose proof (le_u64 _ _ (proj1 (end_ok p pi (Some g) (cc_of q tr) t (tr_vu tr))) T13) as T13'.
    exact (conj T1 (conj T2 (conj T3 (conj T4 (conj T5 (conj T6 (conj T7 (conj T8 (conj T9
      (conj T10 (conj T11 (conj T12 T13')))))))))))).
Qed.
Theorem ENC_b p rp e rv u : let s := gp_scheme p in Premises p e u ->
  match rv with Some g => Enc (fRegistry s) g | None => True end ->
  Enc (fUnitB s) (gate_b p rp e rv u).
Proof.
  intros s H K. apply review_enc; [|exact K].
  exact (proj1 (premises_enc p e u _) (ENC_holds p e u) H).
Qed.
(* The claim of a released translation is encodable, so C4 applies to the equality of claims. *)
Theorem released_claims_are_encodable s h items i x tr j q : Enc (fUnit s) (UnitOk h items) ->
  nth_error items i = Some x -> item_dec x = DT tr ->
  nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) -> Enc (fCC s) (cc_of q tr).
Proof.
  intros [_ [_ F]] I D J. rewrite Forall_forall in F.
  pose proof (F _ (nth_error_In _ _ I)) as (_ & _ & T). cbn [snd] in T.
  change (Enc (fDecision s) (item_dec x)) in T. rewrite D in T.
  pose proof (F _ (nth_error_In _ _ J)) as (_ & _ & Q).
  destruct T as (_ & _ & T3 & T4 & T5 & T6 & T7 & _ & _ & T10 & T11 & T12 & _).
  destruct Q as (_ & Q2 & _).
  exact (conj T3 (conj T4 (conj T5 (conj Q2 (conj T6 (conj T7 (conj T10 (conj T11 T12)))))))).
Qed.

Print Assumptions C123_b.
Print Assumptions labels_b_distinct.
Print Assumptions C4_b.
Print Assumptions E0a_keeps_its_bytes.
Print Assumptions old_input_Rv_keeps_its_bytes.
Print Assumptions old_labels_keep_their_types.
Print Assumptions ENC_b.
Print Assumptions released_claims_are_encodable.

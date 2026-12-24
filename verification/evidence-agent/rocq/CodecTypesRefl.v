(* W11. The laws of the readers of CodecTypesAlg for every type of the registry
   and every label. Only SItem and Sk need the condition on ℓ, see Fits. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec AdmissibleA CodecSpec
  CodecAlg CodecTypesAlg CodecRefl CodecTextRefl.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* The order of a set in the reader is the order of the encodings. *)
Lemma lexb_spec x : forall y, LexLt x y <-> lexb x y = true.
Proof.
  induction x as [|a x IH]; intros [|b y]; cbn [lexb]; split; intro H;
    try discriminate; try reflexivity.
  - destruct H as [(b & z & E)|(p & a & b & x' & y' & E & _)];
      [discriminate|destruct p; discriminate].
  - left. now exists b, y.
  - destruct H as [(c & z & E)|(p & c & d & x' & y' & _ & E & _)];
      [discriminate|destruct p; discriminate].
  - destruct H as [(c & z & E)|(p & c & d & x' & y' & E & F & L)].
    + injection E as -> ->. rewrite Nat.ltb_irrefl, Nat.eqb_refl. cbn.
      apply IH. left. now exists c, z.
    + destruct p as [|e p]; injection E as -> ->; injection F as -> ->.
      * apply orb_true_iff. left. now apply Nat.ltb_lt.
      * rewrite Nat.ltb_irrefl, Nat.eqb_refl. cbn.
        apply IH. right. now exists p, c, d, x', y'.
  - apply orb_prop in H as [H|H].
    + apply Nat.ltb_lt in H. right. now exists [], a, b, x, y.
    + apply andb_prop in H as [E H]. apply Nat.eqb_eq, byte_ext in E. subst b.
      apply IH in H as [(c & z & ->)|(p & c & d & x' & y' & -> & -> & L)].
      * left. now exists c, z.
      * right. now exists (a :: p), c, d, x', y'.
Qed.

(* ---------- Tactics for sums and records ---------- *)
(* The number of a constructor without arguments, place by place. *)
Local Ltac cases n :=
  repeat (destruct n as [|n];
          [let H := fresh in intro H; injection H as <-; reflexivity|]);
  now destruct n.
(* A sum with arguments: the values one by one, then the places one by one. *)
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
(* A record: the tuple of the fields and its inverse. *)
Local Ltac tup :=
  let t := fresh in intro t;
  repeat match goal with x : (_ * _)%type |- _ => destruct x end; reflexivity.
Local Ltac row :=
  unfold fRow; apply laws_on; [now intros []|tup|]; cbn [kinds tuple follow field].

Section Sums.
Variable P : Prop.
Lemma laws_sid tag : Laws P (@sid tag) pSid.
Proof. apply laws_on; [now intros []|reflexivity|apply laws_u64]. Qed.
Lemma laws_did s tag : Laws P (@did s tag) (pDid s).
Proof. apply laws_on; [now intros []|reflexivity|apply (laws_be P (hash_bytes s))]. Qed.
Lemma laws_bool : Laws P fBool pBool.
Proof. apply laws_enum; [cbn; lia|now intros []|intros n v; cbn; cases n]. Qed.
Lemma laws_status : Laws P fAnchorStatus pStatus.
Proof. apply laws_enum; [cbn; lia|now intros []|intros n v; cbn; cases n]. Qed.
Lemma laws_effect : Laws P fEffect pEffect.
Proof. apply laws_enum; [cbn; lia|now intros []|intros n v; cbn; cases n]. Qed.
Lemma laws_op : Laws P fOp pOp.
Proof. apply laws_enum; [cbn; lia|now intros []|intros n v; cbn; cases n]. Qed.
Lemma laws_reason : Laws P fReason pReason.
Proof. apply laws_enum; [cbn; lia|now intros []|intros n v; cbn; cases n]. Qed.
Lemma laws_tst : Laws P fTSt pTSt.
Proof.
  apply laws_enum; [cbn; lia|now intros []|].
  intros [|n] [] H; [reflexivity|now destruct n].
Qed.
(* Option and Pat over any kind that has the laws. *)
Lemma laws_option {A} (F : Format A) p : Laws P F p -> Laws P (fOption F) (pOption p).
Proof.
  intros [H1 H2]. apply laws_alt.
  - intros HP [x|] r K; (split; [lia|]).
    + exists (pOn Some p). split; [reflexivity|]. rd (H1 HP x r K).
    + exists (pRet None). now split.
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + now repeat split.
    + apply H2 in E as [K ->]. done K.
Qed.
Lemma laws_pat {A} (F : Format A) p : Laws P F p -> Laws P (fPat F) (pPat p).
Proof.
  intro H. apply laws_list in H as [H1 H2]. apply laws_alt.
  - intros HP [|l] r K; (split; [lia|]).
    + exists (pRet Any). now split.
    + exists (pOn OneOf (pList p)). split; [reflexivity|]. rd (H1 HP l r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + now repeat split.
    + apply H2 in E as [K ->]. done K.
Qed.
End Sums.

(* The kinds of the fields, one by one; the named types are left as goals. *)
Local Ltac fields := repeat match goal with
  | |- Laws _ (fPair _ _) _ => apply laws_pair
  | |- Laws _ (fOption _) _ => apply laws_option
  | |- Laws _ (fPat _) _ => apply laws_pat
  | |- Laws _ (fList _) _ => apply laws_list
  | |- Laws _ sid _ => apply laws_sid
  | |- Laws _ (did _) _ => apply laws_did
  | |- Laws _ u64 _ => apply laws_u64
  | |- Laws _ fText _ => apply laws_text
  | |- Laws _ fBytes _ => apply laws_bytes
  | |- Laws _ fBool _ => apply laws_bool
  | |- Laws _ fEffect _ => apply laws_effect
  | |- Laws _ fOp _ => apply laws_op
  | |- Laws _ fAnchorStatus _ => apply laws_status
  | |- Laws _ fTSt _ => apply laws_tst
  | |- Laws _ fReason _ => apply laws_reason
  end.

Section Registry.
Variable P : Prop.
Variable s : Scheme.

(* ---------- Input: manifest, policy, context, skeleton without items, record ---------- *)
Lemma laws_entry_rest : Laws P (kinds (entry_rest s)) (pEntryRest s).
Proof. unfold entry_rest, pEntryRest. cbn [kinds follow field]. fields. Qed.
Lemma laws_entry : Laws P (fEntry s) (pEntry s).
Proof. row. apply laws_pair; [fields|exact laws_entry_rest]. Qed.
Lemma laws_basis : Laws P (fBasis s) (pBasis s).
Proof. row. fields. Qed.
Lemma laws_anchor_rest : Laws P (kinds (anchor_rest s)) (pAnchorRest s).
Proof.
  unfold anchor_rest, pAnchorRest. cbn [kinds follow field]. fields. exact laws_basis.
Qed.
Lemma laws_anchor : Laws P (fAnchor s) (pAnchor s).
Proof. row. apply laws_pair; [fields|exact laws_anchor_rest]. Qed.
Lemma laws_manifest : Laws P (fManifest s) (pManifest s).
Proof.
  row. fields; (apply laws_set; [intros x y; apply lexb_spec|]);
    [exact laws_entry|exact laws_anchor].
Qed.
Lemma laws_rule : Laws P (fRule s) (pRule s).
Proof. row. fields. Qed.
Lemma laws_auth : Laws P (fAuthEntry s) (pAuthEntry s).
Proof. row. fields. Qed.
Lemma laws_policy_rest : Laws P (kinds (policy_rest s)) (pPolicyRest s).
Proof.
  unfold policy_rest, pPolicyRest. cbn [kinds follow field].
  fields; [exact laws_rule|exact laws_auth].
Qed.
Lemma laws_policy : Laws P (fPolicy s) (pPolicy s).
Proof. row. apply laws_pair; [fields|exact laws_policy_rest]. Qed.
Lemma laws_context : Laws P (fContext s) (pContext s).
Proof. row. fields. Qed.
Lemma laws_pay : Laws P fPay pPay.
Proof. unfold fPay, pPay. fields. Qed.
Lemma laws_raw : Laws P fRawUnit pRawUnit.
Proof. row. apply laws_pair; [fields|exact laws_pay]. Qed.
Lemma laws_preq : Laws P (fPageRequest s) (pPageRequest s).
Proof. row. fields. Qed.
Lemma laws_sqbody : Laws P (fSQBody s) (pSQBody s).
Proof. unfold fSQBody, pSQBody. fields. exact laws_preq. Qed.
Lemma laws_frame : Laws P fFrame pFrame.
Proof. unfold fFrame, pFrame. fields. Qed.
Lemma laws_tp : Laws P (fTP s) (pTP s).
Proof. row. fields. Qed.
Lemma laws_record_rest : Laws P (kinds (record_rest s)) (pRecordRest s).
Proof. unfold record_rest, pRecordRest. cbn [kinds follow field]. fields. Qed.
Lemma laws_record : Laws P (fRecord s) (pRecord s).
Proof. row. apply laws_pair; [fields|exact laws_record_rest]. Qed.

(* ---------- Output ---------- *)
Lemma laws_seg : Laws P fSeg pSeg.
Proof. row. fields. Qed.
Lemma laws_page : Laws P (fPageSt s) (pPageSt s).
Proof.
  assert (V : Laws P (did s ** fList (@sid PageTag) ** fSet AnchorLt (did s))%format
                (pPair (@pDid s FacTag) (pPair (pList pSid) (pSet by_id (pDid s))))).
  { fields. apply laws_set; [intros x y; symmetry; apply Nat.ltb_lt|fields]. }
  destruct V as [V1 V2]. destruct (laws_did P s FacTag) as [D1 D2]. apply laws_alt.
  - intros HP [|f ps us|f] r K; (split; [lia|]).
    + exists (pRet NoClaim). now split.
    + eexists. split; [reflexivity|]. rd (V1 HP (f, (ps, us)) r K).
    + eexists. split; [reflexivity|]. rd (D1 HP f r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + now repeat split.
    + apply V2 in E as [K ->].
      repeat match goal with x : (_ * _)%type |- _ => destruct x end. done K.
    + apply D2 in E as [K ->]. done K.
Qed.
Lemma laws_quote : Laws P (fQuoteOut s) (pQuoteOut s).
Proof. row. fields. exact laws_page. Qed.
Lemma laws_trans : Laws P (fTransOut s) (pTransOut s).
Proof. row. fields. exact laws_seg. Qed.
Lemma laws_kind : Laws P fKind pKind.
Proof.
  destruct (laws_sid P PropTag) as [S1 S2]. destruct (laws_u64 P) as [U1 U2].
  apply laws_alt.
  - intros HP [|q|g] r K; (split; [lia|]).
    + exists (pRet KQ). now split.
    + eexists. split; [reflexivity|]. rd (S1 HP q r K).
    + eexists. split; [reflexivity|]. unfold pOn, pU64. rewrite (U1 HP g r K). reflexivity.
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + now repeat split.
    + apply S2 in E as [K ->]. done K.
    + apply U2 in E as [K ->]. done K.
Qed.
Lemma laws_decision : Laws P (fDecision s) (pDecision s).
Proof.
  destruct laws_quote as [Q1 Q2], laws_trans as [T1 T2], (laws_reason P) as [R1 R2].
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
Lemma laws_item : Laws P (fItem s) (pItem s).
Proof. row. fields; [exact laws_kind|exact laws_decision]. Qed.
Lemma laws_header : Laws P (fHeader s) (pHeader s).
Proof. row. fields. exact laws_context. Qed.
Lemma laws_unit : Laws P (fUnit s) (pUnit s).
Proof.
  assert (V : Laws P (fHeader s ** fList (fItem s))%format
                (pPair (pHeader s) (pList (pItem s))))
    by (apply laws_pair; [exact laws_header|apply laws_list; exact laws_item]).
  destruct V as [V1 V2], (laws_reason P) as [R1 R2]. apply laws_alt.
  - intros HP [h l|w] r K; (split; [lia|]); (eexists; split; [reflexivity|]).
    + rd (V1 HP (h, l) r K).
    + rd (R1 HP w r K).
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + apply V2 in E as [K ->]. destruct p as [h l]. done K.
    + apply R2 in E as [K ->]. done K.
Qed.
End Registry.

(* ---------- The frame of an item ---------- *)
Section Frame.
Variable s : Scheme.
(* The body of SQ takes ℓ + 17 bytes, with a claim of a page 2·ℓ + 18. *)
Lemma sqbody_length ev off len pr : length (enc (fSQBody s) (ev, (off, (len, pr)))) =
  match pr with None => hash_bytes s + 17 | Some _ => 2 * hash_bytes s + 18 end.
Proof.
  destruct pr as [[f []]|]; unfold fSQBody, fPageRequest, fRow, fBool;
    cbn [enc fPair fst snd fOption fSum on did dig u64 kinds tuple follow field con0
         fNoArgs requested_fac fallback];
    rewrite ?length_app; cbn [length]; rewrite ?length_app, !be_length; cbn [length]; lia.
Qed.
Lemma stbody_length qr : length (enc fSTBody qr) = 8.
Proof. exact (be_length 8 _). Qed.
Lemma le_u64 a b : a <= b -> bounded b -> bounded a.
Proof. exact (Nat.le_lt_trans a b (2 ^ 64)). Qed.
Lemma tags_small : FrameFits s -> bounded tag_SQ /\ bounded tag_ST /\ bounded 8.
Proof.
  intro H. repeat split; (eapply le_u64; [|exact H]); unfold tag_SQ, tag_ST; lia.
Qed.
Theorem laws_sitem : Laws (FrameFits s) (fSItem s) (pSItem s).
Proof.
  destruct (laws_frame (FrameFits s)) as [F1 F2].
  destruct (laws_sqbody True s) as [Q1 Q2]. destruct (laws_sid True PropTag) as [S1 S2].
  pose proof (dec_c1 _ _ (Q1 I)) as QD. pose proof (dec_c1 _ _ (S1 I)) as SD. split.
  - intros HF v r K. destruct (tags_small HF) as (T0 & T1 & T8). unfold pSItem.
    destruct v as [p ev off len pr|p qr|p g b]; cbn [enc Enc fSItem] in *.
    + destruct K as [Kp Kb].
      rewrite (F1 HF (tag_SQ, (p, enc (fSQBody s) (ev, (off, (len, pr))))) r).
      * cbn [bind unframe]. change (tag_SQ =? tag_SQ) with true. cbn iota.
        now rewrite (QD _ Kb).
      * split; [exact T0|split; [exact Kp|]]. cbn [fst snd].
        change (bounded (length (enc (fSQBody s) (ev, (off, (len, pr)))))).
        rewrite sqbody_length. eapply le_u64; [|exact HF]. destruct pr; lia.
    + destruct K as [Kp Kb]. rewrite (F1 HF (tag_ST, (p, enc fSTBody qr)) r).
      * cbn [bind unframe]. change (tag_ST =? tag_SQ) with false.
        change (tag_ST =? tag_ST) with true. cbn iota.
        now rewrite (SD qr Kb : dec pSTBody (enc fSTBody qr) = Some qr).
      * split; [exact T1|split; [exact Kp|]]. cbn [fst snd].
        change (bounded (length (enc fSTBody qr))). now rewrite stbody_length.
    + destruct K as (Kp & Kg & Kn & Kb).
      rewrite (F1 HF (g, (p, b)) r (conj Kg (conj Kp Kb))). cbn [bind unframe].
      destruct (g =? tag_SQ) eqn:G0.
      { apply Nat.eqb_eq in G0. exfalso. apply Kn. rewrite G0. now left. }
      destruct (g =? tag_ST) eqn:G1; [|reflexivity].
      apply Nat.eqb_eq in G1. exfalso. apply Kn. rewrite G1. right. now left.
  - intros b v r H. unfold pSItem in H.
    destruct (pFrame b) as [[[g [p x]] t]|] eqn:E; [|discriminate]. cbn [bind] in H.
    destruct (unframe s (g, (p, x))) as [w|] eqn:U; [|discriminate].
    injection H as <- <-. apply F2 in E as [(Kg & Kp & Kx) ->].
    cbn [fst snd] in Kg, Kp, Kx. unfold unframe in U.
    destruct (g =? tag_SQ) eqn:G0; [|destruct (g =? tag_ST) eqn:G1].
    + destruct (dec (pSQBody s) x) as [[ev [off [len pr]]]|] eqn:D; [|discriminate].
      injection U as <-. apply (dec_c2 _ _ Q2) in D as [K <-].
      apply Nat.eqb_eq in G0. subst g. split; [split; [exact Kp|exact K]|reflexivity].
    + destruct (dec pSTBody x) as [qr|] eqn:D; [|discriminate].
      injection U as <-. apply (dec_c2 _ _ S2) in D as [K <-].
      apply Nat.eqb_eq in G1. subst g. split; [split; [exact Kp|exact K]|reflexivity].
    + injection U as <-. apply Nat.eqb_neq in G0. apply Nat.eqb_neq in G1.
      split; [|reflexivity]. cbn [Enc fSItem].
      split; [exact Kp|split; [exact Kg|split; [|exact Kx]]].
      intros [T|[T|[]]]; [now apply G0|now apply G1].
Qed.
Lemma laws_sk : Laws (FrameFits s) (fSk s) (pSk s).
Proof. row. fields. exact laws_sitem. Qed.

(* ---------- Every label, every type ---------- *)
Theorem laws_label P m : Laws P (label_fmt s m) (label_prs s m).
Proof.
  destruct m; cbn [label_fmt label_prs].
  - apply laws_entry_rest.
  - apply laws_anchor_rest.
  - apply laws_manifest.
  - apply laws_policy_rest.
  - apply laws_record_rest.
  - apply laws_bytes.
  - apply laws_pay.
  - apply laws_quote.
  - apply laws_trans.
  - apply laws_unit.
  - fields. apply laws_record.
  - fields. apply laws_policy.
  - fields. split; [intros _ []|intros b []].
  - apply (laws_pair P (@did s RevTag)); fields.
Qed.
Theorem laws_all t : Laws (Fits s t) (fmt s t) (prs s t).
Proof.
  destruct t; cbn [fmt prs Fits].
  - apply laws_entry.
  - apply laws_basis.
  - apply laws_anchor.
  - apply laws_manifest.
  - apply laws_rule.
  - apply laws_auth.
  - apply laws_policy.
  - apply laws_context.
  - apply laws_raw.
  - apply laws_preq.
  - exact laws_sk.
  - apply laws_tp.
  - apply laws_record.
  - apply laws_seg.
  - apply laws_quote.
  - apply laws_trans.
  - apply laws_item.
  - apply laws_header.
  - apply laws_bool.
  - apply laws_status.
  - apply laws_effect.
  - apply laws_op.
  - apply laws_page.
  - apply laws_tst.
  - apply laws_kind.
  - apply laws_decision.
  - apply laws_unit.
  - apply laws_reason.
  - exact laws_sitem.
  - apply laws_label.
Qed.
End Frame.

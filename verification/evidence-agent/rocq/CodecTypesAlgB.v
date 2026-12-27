(* W9. Readers for the types of CodecSpecB, the types under the 20 labels and obj. The order of the
   fields and the numbers of the constructors are those of CodecSpecB. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes ManifestAlg CodecSpec CodecAlg CodecTypesAlg ReviewSpec
  AdmissibleB CodecSpecB.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope reader_scope.

(* ---------- Types without parameters of σ ---------- *)
(* The place of a constructor in the list is its number: 26 and 27 follow the reasons of E0a. *)
Definition all_reason_b : list ReasonB :=
  map Known_a all_reason ++ [By_review review_unavailable; By_review review_negative].
Definition pVerdict : parser Verdict := pEnum [Accept; Reject; Contested].
Definition pReasonB : parser ReasonB := pEnum all_reason_b.
(* PairLt of V. *)
Definition pair_ltb (x y : ProtoId * ReportId) : bool :=
  (id_nat (fst x) <? id_nat (fst y)) ||
  (id_eqb (fst x) (fst y) && (id_nat (snd x) <? id_nat (snd y))).

Section Scheme.
Variable s : Scheme.

(* ---------- Reports, events, the registry ---------- *)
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
Definition pRegRow : parser RegRow :=
  pAlt [pOn (fun '(w, r) => RowR w r) (pU64 ** pReport);
        pOn (fun '(w, e) => RowE w e) (pU64 ** pEvent)].
Definition pRegistry : parser Registry :=
  pOn (fun '(p, (e, r)) => mkRegistry p e r) (pDid s ** pList (pAuthEntry s) ** pList pRegRow).

(* ---------- Output ---------- *)
Definition pTStB : parser TStB :=
  pAlt [pRet Unreviewed_b; pOn Reviewed (pSet pair_ltb (pDid s ** pDid s))].
Definition pTransOutB : parser TransOutB :=
  pOn (fun '(p, (q, (r, (a, (n, (l, (g, (st, (i, (pr, (m, (gl, v)))))))))))) =>
         mkTransB p q r a n l g st i pr m gl v)
    (pSid ** pSid ** pDid s ** pU64 ** pU64 ** pSid ** pList pSeg ** pTStB ** pDid s ** pSid **
     pSid ** pOption (pDid s) ** pU64).
Definition pDecisionB : parser DecisionB :=
  pAlt [pOn DQb (pQuoteOut s); pOn DTb pTransOutB; pOn DWb pReasonB].
Definition pItemB : parser ItemB :=
  pOn (fun '(p, (k, d)) => mkItemB p k d) (pSid ** pKind ** pDecisionB).
Definition pUnitB : parser UnitB :=
  pAlt [pOn (fun '(h, l) => UnitOkB h l) (pHeader s ** pList pItemB); pOn UnitWB pReasonB].

(* ---------- The closed lists of the types and of the labels ---------- *)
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
Definition prsB (t : TyB) : parser (denB t) :=
  match t return parser (denB t) with
  | BCC => pCC | BReportCore => pReportCore | BReport => pReport | BEventCore => pEventCore
  | BEvent => pEvent | BRegistry => pRegistry
  | BVerdict => pVerdict | BAction => pAction | BRow => pRegRow | BTSt => pTStB
  | BReason => pReasonB
  | BTransOut => pTransOutB | BDecision => pDecisionB | BItem => pItemB | BUnit => pUnitB
  | BUnder m => labelB_prs m end.
(* obj(m,·) of the scheme number n, as pObj of CodecTypesAlg. *)
Definition pObjB (n : nat) (m : LabelB) : parser (LabelTyB m) :=
  pLit (enc fBytes (ascii_bytes (labelB_ds m)) ++ enc u64 n) (labelB_prs m).
End Scheme.

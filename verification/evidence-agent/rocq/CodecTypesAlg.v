(* W11. Readers for every type of the registry, the frame of an item, the types
   under the labels and obj. The order of the fields and the numbers of the
   constructors are those of CodecSpec. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types CodecSpec CodecAlg.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Declare Scope reader_scope.
Delimit Scope reader_scope with reader.
Notation "p ** q" := (pPair p q) (at level 41, right associativity) : reader_scope.
Local Open Scope reader_scope.

(* ---------- Types without parameters of σ ---------- *)
Definition pU64 : parser nat := pNat 8.
Definition pSid {tag} : parser (Id tag) := pOn mkId pU64.
Definition pOption {A} (p : parser A) : parser (option A) := pAlt [pRet None; pOn Some p].
Definition pPat {A} (p : parser A) : parser (Pat A) :=
  pAlt [pRet Any; pOn OneOf (pList p)].
(* The place of a constructor in the list is its number. *)
Definition all_bool : list bool := [false; true].
Definition all_status : list AnchorStatus := [verified; candidate; unavailable].
Definition all_effect : list Effect := [AllowRule; DenyRule].
Definition all_op : list Op :=
  [citation; translation; derived_display; external_model; ocr; acquisition; storage;
   index; discovery; remote_view; export; log; debug; cache; offline; redistribution].
Definition all_tst : list TStA := [Unreviewed].
Definition all_reason : list Reason :=
  [malformed_unit; invalid_snapshot; invalid_policy; stale_policy; invalid_context;
   invalid_unit; missing_entry; evidence_revoked; bad_span; unverified_boundary;
   context_mismatch; permission_denied; permission_unknown; permission_revoked;
   unverified_page; unsupported_type; missing_basis; missing_payload; missing_record;
   ambiguous_payload; ambiguous_record; malformed_payload; malformed_response;
   bad_segmentation; record_mismatch; invalid_record].
Definition pBool : parser bool := pEnum all_bool.
Definition pStatus : parser AnchorStatus := pEnum all_status.
Definition pEffect : parser Effect := pEnum all_effect.
Definition pOp : parser Op := pEnum all_op.
Definition pTSt : parser TStA := pEnum all_tst.
Definition pReason : parser Reason := pEnum all_reason.
Definition pKind : parser Kind := pAlt [pRet KQ; pOn KT pSid; pOn KX pU64].
Definition pEmpty : parser Empty_set := fun _ => None.
Definition pPay : parser Payload := pList (pSid ** pBytes).
Definition pRawUnit : parser RawUnit := pOn (fun '(b, p) => mkRawUnit b p) (pBytes ** pPay).
Definition pSeg : parser Seg :=
  pOn (fun '(o, (n, x)) => mkSeg o n x) (pU64 ** pU64 ** pText).
Definition pFrame : parser (nat * (PropId * Bytes)) := pU64 ** pSid ** pBytes.

Section Scheme.
Variable s : Scheme.
Definition pDid {tag} : parser (Id tag) := pOn mkId (pNat (hash_bytes s)).

(* ---------- Manifest ---------- *)
Definition pEntryRest : parser EntryRest :=
  pDid ** pOption pU64 ** pDid ** pU64 ** pText ** pText ** pText ** pList pU64 ** pDid.
Definition pEntry : parser Entry :=
  pOn (fun '(i, (r, (n, (o, (b, (x, (l, (c, (a, g))))))))) => mkEntry i r n o b x l c a g)
    (pDid ** pEntryRest).
Definition pBasis : parser AnchorBasis :=
  pOn (fun '(m, (r, p)) => mkBasis m r p) (pU64 ** pOption pSid ** pDid).
Definition pAnchorRest : parser AnchorRest :=
  pDid ** pU64 ** pU64 ** pDid ** pSid ** pText ** pStatus ** pBasis.
Definition pAnchor : parser Anchor :=
  pOn (fun '(i, (r, (o, (n, (f, (p, (l, (st, b)))))))) => mkAnchor i r o n f p l st b)
    (pDid ** pAnchorRest).
(* The order of M.E and M.A is the order of the encodings, that of the anchors
   of a page is the order of the numbers. *)
Definition by_encb {A} (F : Format A) (x y : A) : bool := lexb (enc F x) (enc F y).
Definition by_id {tag} (x y : Id tag) : bool := id_nat x <? id_nat y.
Definition pManifest : parser Manifest :=
  pOn (fun '(n, (e, a)) => mkManifest n e a)
    (pU64 ** pSet (by_encb (fEntry s)) pEntry ** pSet (by_encb (fAnchor s)) pAnchor).

(* ---------- Policy and context ---------- *)
Definition pRule : parser Rule :=
  pOn (fun '(i, (e, (sj, (ob, (te, (pu, (op, (pr, (b, (f, u)))))))))) =>
         mkRule i e sj ob te pu op pr b f u)
    (pSid ** pEffect ** pPat pSid ** pPat pDid ** pPat pSid ** pPat pSid ** pOp **
     pPat pSid ** pSid ** pU64 ** pU64).
Definition pAuthEntry : parser AuthEntry :=
  pOn (fun '(r, (k, (p, (l, (f, (u, v)))))) => mkAuthEntry r k p l f u v)
    (pSid ** pDid ** pDid ** pPat pSid ** pU64 ** pU64 ** pOption pU64).
Definition pPolicyRest : parser PolicyRest :=
  pU64 ** pU64 ** pList pRule ** pList (pSid ** pU64) ** pList (pDid ** pU64) **
  pList (pDid ** pU64) ** pList (pDid ** pU64) ** pList pAuthEntry.
Definition pPolicy : parser Policy :=
  pOn (fun '(i, (st, (d, (r, (b, (o, (e, (a, au)))))))) => mkPolicy i st d r b o e a au)
    (pDid ** pPolicyRest).
Definition pContext : parser RequestContext :=
  pOn (fun '(sj, (te, (pu, (lo, se)))) => mkContext sj te pu lo se)
    (pSid ** pSid ** pSid ** pSid ** pOption pDid).

(* ---------- Skeleton ---------- *)
Definition pPageRequest : parser PageRequest :=
  pOn (fun '(f, b) => mkPageRequest f b) (pDid ** pBool).
Definition pSQBody : parser (EvId * (nat * (nat * option PageRequest))) :=
  pDid ** pU64 ** pU64 ** pOption pPageRequest.
Definition pSTBody : parser PropId := pSid.
(* The body of a known tag is read to its end as the body of that kind. If this
   fails, the item is refused and does not become SX. *)
Definition unframe (x : nat * (PropId * Bytes)) : option SItem :=
  let '(g, (pid, body)) := x in
  if g =? tag_SQ then
    match dec pSQBody body with
    | Some (ev, (off, (len, preq))) => Some (SQ pid ev off len preq)
    | None => None
    end
  else if g =? tag_ST then
    match dec pSTBody body with Some qr => Some (ST pid qr) | None => None end
  else Some (SX pid g body).
Definition pSItem : parser SItem := fun b =>
  bind (pFrame b) (fun x r => match unframe x with Some v => Some (v, r) | None => None end).
Definition pSk : parser Sk := pOn (fun '(u, l) => mkSk u l) (pSid ** pList pSItem).
Definition pTP : parser TP := pOn (fun '(p, l) => mkTP p l) (pDid ** pSid).

(* ---------- Record ---------- *)
Definition pRecordRest : parser RecordRest :=
  pOp ** pSid ** pDid ** pSid ** pSid ** pU64 ** pU64 ** pSid ** pOption pDid ** pSid **
  pSid ** pDid ** pBytes ** pU64 ** pDid.
Definition pRecord : parser PepRecord :=
  pOn (fun '(i, (o, (sj, (ob, (te, (pu, (a, (n, (l, (g, (pr, (m, (q, (x, (t, d)))))))))))))))
         => mkPepRecord i o sj ob te pu a n l g pr m q x t d)
    (pDid ** pRecordRest).

(* ---------- Output ---------- *)
Definition pPageSt : parser PageSt :=
  pAlt [pRet NoClaim;
        pOn (fun '(f, (ps, us)) => Verified f ps us) (pDid ** pList pSid ** pSet by_id pDid);
        pOn TextOnly pDid].
Definition pQuoteOut : parser QuoteOut :=
  pOn (fun '(p, (x, (e, (o, (n, (r, (b, (g, (a, (k, (d, (pg, v)))))))))))) =>
         mkQuote p x e o n r b g a k d pg v)
    (pSid ** pText ** pDid ** pU64 ** pU64 ** pDid ** pDid ** pDid ** pU64 ** pDid **
     pDid ** pPageSt ** pU64).
Definition pTransOut : parser TransOut :=
  pOn (fun '(p, (q, (r, (a, (n, (l, (g, (st, (i, (pr, (m, (gl, v)))))))))))) =>
         mkTrans p q r a n l g st i pr m gl v)
    (pSid ** pSid ** pDid ** pU64 ** pU64 ** pSid ** pList pSeg ** pTSt ** pDid ** pSid **
     pSid ** pOption pDid ** pU64).
Definition pDecision : parser Decision :=
  pAlt [pOn DQ pQuoteOut; pOn DT pTransOut; pOn DW pReason].
Definition pItem : parser Item :=
  pOn (fun '(p, (k, d)) => mkItem p k d) (pSid ** pKind ** pDecision).
Definition pHeader : parser Header :=
  pOn (fun '(u, (k, (p, (c, t)))) => mkHeader u k p c t)
    (pSid ** pDid ** pDid ** pContext ** pU64).
Definition pUnit : parser Unit :=
  pAlt [pOn (fun '(h, l) => UnitOk h l) (pHeader ** pList pItem); pOn UnitW pReason].

(* ---------- The closed lists of the types and of the labels ---------- *)
Definition label_prs (m : Label) : parser (LabelTy m) :=
  match m return parser (LabelTy m) with
  | LEntry => pEntryRest
  | LAnchor => pAnchorRest
  | LManifest => pManifest
  | LPolicy => pPolicyRest
  | LPepRecord => pRecordRest
  | LSkeleton => pBytes
  | LTPayload => pPay
  | LQuote => pQuoteOut
  | LTranslation => pTransOut
  | LUnit => pUnit
  | LInputO => pU64 ** pList pRecord
  | LInputH => pU64 ** pList pPolicy
  | LInputRv => pU64 ** pOption pEmpty
  | LPepSource => pDid ** pU64 ** pU64 ** pText
  end.
Definition prs (t : Ty) : parser (den t) :=
  match t return parser (den t) with
  | REntry => pEntry | RBasis => pBasis | RAnchor => pAnchor | RManifest => pManifest
  | RRule => pRule | RAuthEntry => pAuthEntry | RPolicy => pPolicy | RContext => pContext
  | RRawUnit => pRawUnit | RPageRequest => pPageRequest | RSk => pSk | RTP => pTP
  | RRecord => pRecord | RSeg => pSeg | RQuoteOut => pQuoteOut | RTransOut => pTransOut
  | RItem => pItem | RHeader => pHeader
  | RBool => pBool | RAnchorStatus => pStatus | REffect => pEffect | ROp => pOp
  | RPageSt => pPageSt | RTSt => pTSt | RKind => pKind | RDecision => pDecision
  | RUnit => pUnit | RReason => pReason
  | RSItem => pSItem
  | RUnder m => label_prs m
  end.
(* obj(m,·) of the scheme number n. The bytes of the label and of the number
   are compared as they are, without reading them as values. *)
Definition pObj (n : nat) (m : Label) : parser (LabelTy m) :=
  pLit (enc fBytes (ascii_bytes (label_ds m)) ++ enc u64 n) (label_prs m).
End Scheme.

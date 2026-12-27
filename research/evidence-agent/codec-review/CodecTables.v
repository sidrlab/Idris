(* The tables of ../CODEC.md as executable definitions over the accepted types of
   verification/evidence-agent/rocq: formats, field order, constructor numbers,
   tags. Material of the instantiation check, not a W11 module. *)
From Stdlib Require Import String Ascii NArith Bool Arith List.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg ByteAlg.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

(* ---------- Bytes and numbers ---------- *)
Definition byte0 : Byte := mkByte 0 eq_refl.
Definition byte (n : nat) : Byte :=
  match byte_of_nat (n mod 256) with Some b => b | None => byte0 end.
(* BE_k(n), most significant byte first *)
Fixpoint be (k n : nat) : Bytes :=
  match k with 0 => [] | S k' => be k' (n / 256) ++ [byte n] end.
Definition nb (bs : Bytes) : nat := fold_left (fun a b => a * 256 + byte_nat b) bs 0.
Definition fits (w n : nat) : bool := (N.of_nat n <? 2 ^ N.of_nat w)%N.
Fixpoint split_at (k : nat) (b : Bytes) : option (Bytes * Bytes) :=
  match k, b with
  | 0, _ => Some ([], b)
  | S k', x :: r => match split_at k' r with Some (h, t) => Some (x :: h, t) | None => None end
  | S _, [] => None
  end.
Fixpoint beqb (x y : Bytes) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => (byte_nat a =? byte_nat b) && beqb x' y'
  | _, _ => false
  end.
Fixpoint lexb (x y : Bytes) : bool :=
  match x, y with
  | [], _ :: _ => true
  | _, [] => false
  | a :: x', b :: y' =>
      (byte_nat a <? byte_nat b) || ((byte_nat a =? byte_nat b) && lexb x' y')
  end.

(* ---------- Formats: enc, the area Enc (decided), reading with remainder ---------- *)
Record Fmt (A : Type) := mkFmt {
  enc : A -> Bytes; ok : A -> bool; prs : Bytes -> option (A * Bytes)
}.
Arguments mkFmt {A} _ _ _. Arguments enc {A} _ _. Arguments ok {A} _ _. Arguments prs {A} _ _.
(* The whole input is consumed, the value is in Enc, its encoding is the input. *)
Definition dec {A} (F : Fmt A) (b : Bytes) : option A :=
  match prs F b with
  | Some (v, []) => if ok F v && beqb (enc F v) b then Some v else None
  | _ => None
  end.
Definition bind {A B} (x : option (A * Bytes)) (f : A -> Bytes -> option (B * Bytes)) :=
  match x with Some (v, r) => f v r | None => None end.
Definition ret {A B} (g : A -> B) (x : option (A * Bytes)) : option (B * Bytes) :=
  match x with Some (v, r) => Some (g v, r) | None => None end.

Definition fNat (k : nat) : Fmt nat :=
  mkFmt (be k) (fits (8 * k))
    (fun b => match split_at k b with Some (h, r) => Some (nb h, r) | None => None end).
Definition u64 := fNat 8.
Definition fIso {A B} (to : A -> B) (from : B -> A) (F : Fmt B) : Fmt A :=
  mkFmt (fun a => enc F (to a)) (fun a => ok F (to a)) (fun b => ret from (prs F b)).
Definition fId {tag} (F : Fmt nat) : Fmt (Id tag) := fIso id_nat mkId F.
Definition fPair {A B} (F : Fmt A) (G : Fmt B) : Fmt (A * B) :=
  mkFmt (fun p => enc F (fst p) ++ enc G (snd p))
        (fun p => ok F (fst p) && ok G (snd p))
        (fun b => bind (prs F b) (fun x r => ret (pair x) (prs G r))).
Notation "F ** G" := (fPair F G) (at level 41, right associativity).
Definition fBytes : Fmt Bytes :=
  mkFmt (fun x => be 8 (length x) ++ x) (fun x => fits 64 (length x))
        (fun b => bind (prs u64 b) (fun n r => split_at n r)).
Fixpoint prs_n {A} (F : Fmt A) (n : nat) (b : Bytes) : option (list A * Bytes) :=
  match n with
  | 0 => Some ([], b)
  | S n' => bind (prs F b) (fun x r => ret (cons x) (prs_n F n' r))
  end.
Definition fList {A} (F : Fmt A) : Fmt (list A) :=
  mkFmt (fun l => be 8 (length l) ++ concat (map (enc F) l))
        (fun l => fits 64 (length l) && forallb (ok F) l)
        (fun b => bind (prs u64 b) (fun n r => prs_n F n r)).
Fixpoint incr {A} (lt : A -> A -> bool) (l : list A) : bool :=
  match l with
  | x :: (y :: _) as t => lt x y && incr lt t
  | _ => true
  end.
(* A set field: a list that increases strictly in the given order. *)
Definition fSet {A} (lt : A -> A -> bool) (F : Fmt A) : Fmt (list A) :=
  mkFmt (enc (fList F)) (fun l => ok (fList F) l && incr lt l) (prs (fList F)).
Definition by_enc {A} (F : Fmt A) (x y : A) : bool := lexb (enc F x) (enc F y).
Definition by_id {tag} (x y : Id tag) : bool := id_nat x <? id_nat y.
(* A sum: the byte of the constructor number, then its arguments. *)
Definition fSum {A} (num : A -> nat) (args : A -> Bytes) (okA : A -> bool)
  (rd : nat -> Bytes -> option (A * Bytes)) : Fmt A :=
  mkFmt (fun v => byte (num v) :: args v) okA
        (fun b => match b with x :: r => rd (byte_nat x) r | [] => None end).
Definition fEnum {A} (num : A -> nat) (all : list A) : Fmt A :=
  fSum num (fun _ => []) (fun _ => true)
       (fun n r => match nth_error all n with Some v => Some (v, r) | None => None end).
Definition fOpt {A} (F : Fmt A) : Fmt (option A) :=
  fSum (fun v => match v with None => 0 | Some _ => 1 end)
       (fun v => match v with None => [] | Some x => enc F x end)
       (fun v => match v with None => true | Some x => ok F x end)
       (fun n r => match n with 0 => Some (None, r) | 1 => ret Some (prs F r) | _ => None end).
Definition fPat {A} (F : Fmt A) : Fmt (Pat A) :=
  fSum (fun v => match v with Any => 0 | OneOf _ => 1 end)
       (fun v => match v with Any => [] | OneOf l => enc (fList F) l end)
       (fun v => match v with Any => true | OneOf l => ok (fList F) l end)
       (fun n r => match n with 0 => Some (Any, r) | 1 => ret OneOf (prs (fList F) r) | _ => None end).
(* false = 0, true = 1 *)
Definition fBool : Fmt bool := fEnum (fun b : bool => if b then 1 else 0) [false; true].

(* ---------- UTF-8, RFC 3629 ---------- *)
Definition enc_sc (c : nat) : Bytes :=
  if c <? 128 then [byte c]
  else if c <? 2048 then [byte (192 + c / 64); byte (128 + c mod 64)]
  else if c <? 65536 then
    [byte (224 + c / 4096); byte (128 + (c / 64) mod 64); byte (128 + c mod 64)]
  else [byte (240 + c / 262144); byte (128 + (c / 4096) mod 64);
        byte (128 + (c / 64) mod 64); byte (128 + c mod 64)].
Definition prs_sc (b : Bytes) : option (nat * Bytes) :=
  match map byte_nat b, b with
  | a :: _, _ :: r1 =>
      if a <? 128 then Some (a, r1)
      else match r1 with
      | x1 :: r2 =>
        if a <? 224 then Some ((a - 192) * 64 + (byte_nat x1 - 128), r2)
        else match r2 with
        | x2 :: r3 =>
          if a <? 240 then
            Some ((a - 224) * 4096 + (byte_nat x1 - 128) * 64 + (byte_nat x2 - 128), r3)
          else match r3 with
          | x3 :: r4 => Some ((a - 240) * 262144 + (byte_nat x1 - 128) * 4096 +
                              (byte_nat x2 - 128) * 64 + (byte_nat x3 - 128), r4)
          | [] => None
          end
        | [] => None
        end
      | [] => None
      end
  | _, _ => None
  end.
Fixpoint prs_scs (fuel : nat) (b : Bytes) : option Text :=
  match b, fuel with
  | [], _ => Some []
  | _ :: _, 0 => None
  | _ :: _, S f => match prs_sc b with
                   | Some (c, r) => match prs_scs f r with Some cs => Some (c :: cs) | None => None end
                   | None => None
                   end
  end.
Definition utf8 (x : Text) : Bytes := concat (map enc_sc x).
Definition fText : Fmt Text :=
  mkFmt (fun x => be 8 (length (utf8 x)) ++ utf8 x)
        (fun x => forallb scalarb x && fits 64 (utf8len x))
        (fun b => bind (prs fBytes b) (fun h r =>
           match prs_scs (length h) h with Some x => Some (x, r) | None => None end)).

(* ---------- Constants of σ ---------- *)
Definition tag_SQ := 0.
Definition tag_ST := 1.
Definition known_tags := [tag_SQ; tag_ST].
Definition num_status s := match s with verified => 0 | candidate => 1 | unavailable => 2 end.
Definition all_status := [verified; candidate; unavailable].
Definition num_eff e := match e with AllowRule => 0 | DenyRule => 1 end.
Definition all_eff := [AllowRule; DenyRule].
Definition all_op := [citation; translation; derived_display; external_model; ocr;
  acquisition; storage; index; discovery; remote_view; export; log; debug; cache;
  offline; redistribution].
Definition num_op o := match o with
  | citation => 0 | translation => 1 | derived_display => 2 | external_model => 3
  | ocr => 4 | acquisition => 5 | storage => 6 | index => 7 | discovery => 8
  | remote_view => 9 | export => 10 | log => 11 | debug => 12 | cache => 13
  | offline => 14 | redistribution => 15 end.
Definition all_reason := [malformed_unit; invalid_snapshot; invalid_policy; stale_policy;
  invalid_context; invalid_unit; missing_entry; evidence_revoked; bad_span;
  unverified_boundary; context_mismatch; permission_denied; permission_unknown;
  permission_revoked; unverified_page; unsupported_type; missing_basis; missing_payload;
  missing_record; ambiguous_payload; ambiguous_record; malformed_payload;
  malformed_response; bad_segmentation; record_mismatch; invalid_record].
Definition num_reason w := match w with
  | malformed_unit => 0 | invalid_snapshot => 1 | invalid_policy => 2 | stale_policy => 3
  | invalid_context => 4 | invalid_unit => 5 | missing_entry => 6 | evidence_revoked => 7
  | bad_span => 8 | unverified_boundary => 9 | context_mismatch => 10
  | permission_denied => 11 | permission_unknown => 12 | permission_revoked => 13
  | unverified_page => 14 | unsupported_type => 15 | missing_basis => 16
  | missing_payload => 17 | missing_record => 18 | ambiguous_payload => 19
  | ambiguous_record => 20 | malformed_payload => 21 | malformed_response => 22
  | bad_segmentation => 23 | record_mismatch => 24 | invalid_record => 25 end.

(* ---------- Types of σ; ell = ℓ_H ---------- *)
Section Scheme.
Variable ell : nat.
Definition dig := fNat ell.
Definition sid {tag} : Fmt (Id tag) := fId u64.
Definition did {tag} : Fmt (Id tag) := fId dig.

Definition fEntryBody : Fmt (RevId * (option nat * (ObjId * (nat * (Text * (Text *
    (Text * (list nat * OriginId)))))))) :=
  did ** fOpt u64 ** did ** u64 ** fText ** fText ** fText ** fList u64 ** did.
Definition fEntry : Fmt Entry := fIso
  (fun e => (eid e, (erev e, (rlen e, (eobj e, (base e, (txt e, (cl e, (cr e, (att e, orig e))))))))))
  (fun '(i, (r, (l, (o, (b, (t, (c1, (c2, (a, g))))))))) => mkEntry i r l o b t c1 c2 a g)
  (did ** fEntryBody).
Definition fBasis : Fmt AnchorBasis := fIso
  (fun b => (method b, (reviewer b, prov b))) (fun '(m, (r, p)) => mkBasis m r p)
  (u64 ** fOpt sid ** did).
Definition fAnchorBody : Fmt (RevId * (nat * (nat * (FacId * (PageIdx * (Text *
    (AnchorStatus * AnchorBasis))))))) :=
  did ** u64 ** u64 ** did ** sid ** fText ** fEnum num_status all_status ** fBasis.
Definition fAnchor : Fmt Anchor := fIso
  (fun a => (aid a, (arev a, (aoff a, (alen a, (fac a, (page a, (label a, (ast a, basis a)))))))))
  (fun '(i, (r, (o, (n, (f, (p, (l, (s, b)))))))) => mkAnchor i r o n f p l s b)
  (did ** fAnchorBody).
Definition fManifest : Fmt Manifest := fIso
  (fun m => (schema m, (entries m, anchors m))) (fun '(s, (e, a)) => mkManifest s e a)
  (u64 ** fSet (by_enc fEntry) fEntry ** fSet (by_enc fAnchor) fAnchor).

Definition fRule : Fmt Rule := fIso
  (fun r => (rid r, (eff r, (rule_subj r, (rule_obj r, (rule_ter r, (rule_pur r, (rule_op r,
     (rule_prv r, (rule_basis r, (rule_from r, rule_until r)))))))))))
  (fun '(i, (e, (s, (o, (t, (p, (op, (v, (b, (f, u)))))))))) => mkRule i e s o t p op v b f u)
  (sid ** fEnum num_eff all_eff ** fPat sid ** fPat did ** fPat sid ** fPat sid **
   fEnum num_op all_op ** fPat sid ** sid ** u64 ** u64).
Definition fAuth : Fmt AuthEntry := fIso
  (fun a => (auth_reviewer a, (auth_key a, (auth_proto a, (auth_tl a, (auth_from a,
     (auth_until a, auth_revoked a)))))))
  (fun '(r, (k, (p, (l, (f, (u, v)))))) => mkAuthEntry r k p l f u v)
  (sid ** did ** did ** fPat sid ** u64 ** u64 ** fOpt u64).
Definition fPolicyBody : Fmt (Time * (nat * (list Rule * (list (BasisId * Time) *
    (list (RevId * Time) * (list (EvId * Time) * (list (AnchorId * Time) * list AuthEntry))))))) :=
  u64 ** u64 ** fList fRule ** fList (sid ** u64) ** fList (did ** u64) **
  fList (did ** u64) ** fList (did ** u64) ** fList fAuth.
Definition fPolicy : Fmt Policy := fIso
  (fun p => (policy_id p, (iss p, (ttl p, (rules p, (rvb p, (rvo p, (rve p, (rva p, auth p)))))))))
  (fun '(i, (s, (d, (r, (b, (o, (e, (a, u)))))))) => mkPolicy i s d r b o e a u)
  (did ** fPolicyBody).

Definition fContext : Fmt RequestContext := fIso
  (fun c => (c_subj c, (c_ter c, (c_pur c, (c_loc c, c_sel c)))))
  (fun '(s, (t, (p, (l, r)))) => mkContext s t p l r)
  (sid ** sid ** sid ** sid ** fOpt did).
Definition fPreq : Fmt PageRequest := fIso
  (fun p => (requested_fac p, fallback p)) (fun '(f, b) => mkPageRequest f b) (did ** fBool).
(* Fields of a known kind without pid: the body of its frame. *)
Definition fSQb : Fmt (EvId * (nat * (nat * option PageRequest))) :=
  did ** u64 ** u64 ** fOpt fPreq.
Definition fSTb : Fmt PropId := sid.
Definition fFrame : Fmt (nat * (PropId * Bytes)) := u64 ** sid ** fBytes.
Definition frame (s : SItem) : nat * (PropId * Bytes) :=
  match s with
  | SQ p ev off len pr => (tag_SQ, (p, enc fSQb (ev, (off, (len, pr)))))
  | ST p qr => (tag_ST, (p, enc fSTb qr))
  | SX p g b => (g, (p, b))
  end.
Definition unframe (x : nat * (PropId * Bytes)) : option SItem :=
  let '(g, (p, b)) := x in
  if g =? tag_SQ then
    match dec fSQb b with Some (ev, (off, (len, pr))) => Some (SQ p ev off len pr) | None => None end
  else if g =? tag_ST then
    match dec fSTb b with Some qr => Some (ST p qr) | None => None end
  else Some (SX p g b).
Definition known (g : nat) : bool := existsb (Nat.eqb g) known_tags.
Definition ok_item (s : SItem) : bool :=
  match s with
  | SQ p ev off len pr => ok (@sid PropTag) p && ok fSQb (ev, (off, (len, pr)))
  | ST p qr => ok (@sid PropTag) p && ok fSTb qr
  | SX p g b => ok (@sid PropTag) p && ok u64 g && negb (known g) && ok fBytes b
  end.
Definition fSItem : Fmt SItem :=
  mkFmt (fun s => enc fFrame (frame s)) ok_item
        (fun b => bind (prs fFrame b) (fun x r =>
           match unframe x with Some s => Some (s, r) | None => None end)).
Definition fSk : Fmt Sk := fIso
  (fun s => (sk_uid s, sk_items s)) (fun '(u, l) => mkSk u l) (sid ** fList fSItem).
Definition fTP : Fmt TP := fIso
  (fun t => (tp_proc t, tp_tlang t)) (fun '(p, l) => mkTP p l) (did ** sid).
Definition fPay : Fmt Payload := fList (sid ** fBytes).
Definition fRaw : Fmt RawUnit := fIso
  (fun u => (sb u, pay u)) (fun '(s, p) => mkRawUnit s p) (fBytes ** fPay).

Definition fRecordBody : Fmt (Op * (SubjId * (RevId * (TerrId * (PurpId * (nat * (nat *
    (Lang * (option Digest * (ProvId * (ModelVer * (Digest * (Bytes * (Time * PolicyId)))))))))))))) :=
  fEnum num_op all_op ** sid ** did ** sid ** sid ** u64 ** u64 ** sid ** fOpt did ** sid **
  sid ** did ** fBytes ** u64 ** did.
Definition fRecord : Fmt PepRecord := fIso
  (fun r => (rec_id r, (rec_op r, (rec_subj r, (rec_obj r, (rec_ter r, (rec_pur r, (rec_aoff r,
     (rec_len r, (rec_tlang r, (rec_gl r, (rec_prov r, (rec_mver r, (rec_reqd r, (rec_resp r,
     (rec_top r, rec_ppid r))))))))))))))))
  (fun '(i, (o, (s, (b, (t, (p, (a, (n, (l, (g, (v, (m, (q, (x, (u, d))))))))))))))) =>
     mkPepRecord i o s b t p a n l g v m q x u d)
  (did ** fRecordBody).

Definition fSeg : Fmt Seg := fIso
  (fun g => (seg_off g, (seg_len g, seg_tgt g))) (fun '(o, (n, t)) => mkSeg o n t)
  (u64 ** u64 ** fText).
Definition fPageSt : Fmt PageSt :=
  let V := did ** fList sid ** fSet by_id did in
  fSum (fun p => match p with NoClaim => 0 | Verified _ _ _ => 1 | TextOnly _ => 2 end)
       (fun p => match p with NoClaim => [] | Verified f ps us => enc V (f, (ps, us))
                 | TextOnly f => enc (@did FacTag) f end)
       (fun p => match p with NoClaim => true | Verified f ps us => ok V (f, (ps, us))
                 | TextOnly f => ok (@did FacTag) f end)
       (fun n r => match n with 0 => Some (NoClaim, r)
                 | 1 => ret (fun '(f, (ps, us)) => Verified f ps us) (prs V r)
                 | 2 => ret TextOnly (prs did r) | _ => None end).
Definition fQuote : Fmt QuoteOut := fIso
  (fun q => (q_pid q, (q_txt q, (q_ev q, (q_off q, (q_len q, (q_rev q, (q_obj q, (q_orig q,
     (q_aoff q, (q_kid q, (q_ppid q, (q_page q, q_vu q)))))))))))))
  (fun '(p, (x, (e, (o, (n, (r, (b, (g, (a, (k, (d, (s, v)))))))))))) =>
     mkQuote p x e o n r b g a k d s v)
  (sid ** fText ** did ** u64 ** u64 ** did ** did ** did ** u64 ** did ** did ** fPageSt ** u64).
Definition fTSt : Fmt TStA := fEnum (fun _ => 0) [Unreviewed].
Definition fTrans : Fmt TransOut := fIso
  (fun t => (tr_pid t, (tr_qref t, (tr_rev t, (tr_aoff t, (tr_len t, (tr_tlang t, (tr_segs t,
     (tr_st t, (tr_rid t, (tr_prov t, (tr_mver t, (tr_gl t, tr_vu t)))))))))))))
  (fun '(p, (q, (r, (a, (n, (l, (g, (s, (i, (v, (m, (d, u)))))))))))) =>
     mkTrans p q r a n l g s i v m d u)
  (sid ** sid ** did ** u64 ** u64 ** sid ** fList fSeg ** fTSt ** did ** sid ** sid ** fOpt did ** u64).
Definition fReason : Fmt Reason := fEnum num_reason all_reason.
Definition fKind : Fmt Kind :=
  fSum (fun k => match k with KQ => 0 | KT _ => 1 | KX _ => 2 end)
       (fun k => match k with KQ => [] | KT q => enc (@sid PropTag) q | KX g => enc u64 g end)
       (fun k => match k with KQ => true | KT q => ok (@sid PropTag) q | KX g => ok u64 g end)
       (fun n r => match n with 0 => Some (KQ, r) | 1 => ret KT (prs sid r)
                 | 2 => ret KX (prs u64 r) | _ => None end).
Definition fDecision : Fmt Decision :=
  fSum (fun d => match d with DQ _ => 0 | DT _ => 1 | DW _ => 2 end)
       (fun d => match d with DQ q => enc fQuote q | DT t => enc fTrans t | DW w => enc fReason w end)
       (fun d => match d with DQ q => ok fQuote q | DT t => ok fTrans t | DW w => ok fReason w end)
       (fun n r => match n with 0 => ret DQ (prs fQuote r) | 1 => ret DT (prs fTrans r)
                 | 2 => ret DW (prs fReason r) | _ => None end).
Definition fItem : Fmt Item := fIso
  (fun i => (item_pid i, (item_kind i, item_dec i))) (fun '(p, (k, d)) => mkItem p k d)
  (sid ** fKind ** fDecision).
Definition fHeader : Fmt Header := fIso
  (fun h => (h_uid h, (h_kid h, (h_ppid h, (h_c h, h_t h)))))
  (fun '(u, (k, (p, (c, t)))) => mkHeader u k p c t)
  (sid ** did ** did ** fContext ** u64).
Definition fUnit : Fmt Unit :=
  let K := fHeader ** fList fItem in
  fSum (fun u => match u with UnitOk _ _ => 0 | UnitW _ => 1 end)
       (fun u => match u with UnitOk h l => enc K (h, l) | UnitW w => enc fReason w end)
       (fun u => match u with UnitOk h l => ok K (h, l) | UnitW w => ok fReason w end)
       (fun n r => match n with 0 => ret (fun '(h, l) => UnitOk h l) (prs K r)
                 | 1 => ret UnitW (prs fReason r) | _ => None end).
End Scheme.

(* ========== The working scheme: n = 1, ℓ = 32 ========== *)
Definition n_sigma := 1.
Definition L := 32.
Definition str (s : string) : Bytes := map (fun a => byte (nat_of_ascii a)) (list_ascii_of_string s).
Definition obj {A} (ds : string) (F : Fmt A) (v : A) : Bytes :=
  enc fBytes (str ds) ++ be 8 n_sigma ++ enc F v.

(* A value of Enc that is read back; bytes that are refused. *)
Definition rt {A} (F : Fmt A) (v : A) : Prop := ok F v = true /\ dec F (enc F v) = Some v.
Definition refused {A} (F : Fmt A) (b : Bytes) : Prop := dec F b = None.
(* Split conjunctions only: "split" on an equality would start slow unification. *)
Ltac run := unfold rt, refused; repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
Definition bs (l : list nat) : Bytes := map byte l.

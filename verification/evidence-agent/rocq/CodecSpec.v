(* W11. The byte format of the scheme σ of E0a, the area Enc, the laws C1–C5
   and the relation of ENC. Tables and formulas follow
   research/evidence-agent/CODEC.md at b1a13920a987207a06ab7b0733921e023399f95e
   (DECISION §59), over A1-r5 §§2, 15.
   Specification layer: no GateA*, *Alg or *Refl, and no parser. *)
From Stdlib Require Import String Ascii List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec
  OrderInstances AdmissibleA.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* ---------- Bytes and numbers ---------- *)
(* The low byte of n. The second branch is never taken. *)
Definition byte (n : nat) : Byte :=
  match bool_dec (n mod 256 <? 256) true with
  | left H => mkByte (n mod 256) H
  | right _ => mkByte 0 eq_refl
  end.
(* BE_k(n), the most significant byte first. For n outside of k bytes these
   are the k low bytes of n: the total continuation of enc outside Enc. *)
Fixpoint be (k n : nat) : Bytes :=
  match k with 0 => [] | S j => be j (n / 256) ++ [byte n] end.
(* The number written by the given bytes, the most significant byte first. *)
Definition be_value (b : Bytes) : nat :=
  fold_left (fun a x => a * 256 + byte_nat x) b 0.
(* x <_lex y: x is a proper prefix of y, or x is smaller at the first
   different byte after a common prefix. *)
Definition LexLt (x y : Bytes) : Prop :=
  (exists b r, y = x ++ b :: r) \/
  (exists p a b r r', x = p ++ a :: r /\ y = p ++ b :: r' /\ byte_nat a < byte_nat b).

(* ---------- Kinds: enc and Enc of one type ---------- *)
Record Format (A : Type) := mkFormat { enc : A -> Bytes; Enc : A -> Prop }.
Arguments mkFormat {A} _ _.
Arguments enc {A} _ _.
Arguments Enc {A} _ _.

(* The kind of a value read off another one: a field or the number of an id. *)
Definition on {A B} (f : A -> B) (F : Format B) : Format A :=
  mkFormat (fun a => enc F (f a)) (fun a => Enc F (f a)).
Definition fPair {A B} (F : Format A) (G : Format B) : Format (A * B) :=
  mkFormat (fun x => enc F (fst x) ++ enc G (snd x))
           (fun x => Enc F (fst x) /\ Enc G (snd x)).

Definition u64 : Format nat := mkFormat (be 8) bounded.
Definition sid {tag} : Format (Id tag) := on id_nat u64.
Definition fBytes : Format Bytes :=
  mkFormat (fun v => be 8 (length v) ++ v) (fun v => bounded (length v)).

(* 128 = 0x80, 192 = 0xC0, 224 = 0xE0, 240 = 0xF0, 2048 = 0x800, 65536 = 0x10000. *)
Definition utf8_scalar (c : nat) : Bytes :=
  if c <? 128 then [byte c]
  else if c <? 2048 then [byte (192 + c / 2 ^ 6); byte (128 + c mod 2 ^ 6)]
  else if c <? 65536 then
    [byte (224 + c / 2 ^ 12); byte (128 + (c / 2 ^ 6) mod 2 ^ 6);
     byte (128 + c mod 2 ^ 6)]
  else
    [byte (240 + c / 2 ^ 18); byte (128 + (c / 2 ^ 12) mod 2 ^ 6);
     byte (128 + (c / 2 ^ 6) mod 2 ^ 6); byte (128 + c mod 2 ^ 6)].
Definition utf8 (x : Text) : Bytes := concat (map utf8_scalar x).
(* The prefix counts bytes, not scalars. *)
Definition fText : Format Text :=
  mkFormat (fun v => be 8 (utf8len v) ++ utf8 v)
           (fun v => valid v /\ bounded (utf8len v)).

Definition fList {A} (F : Format A) : Format (list A) :=
  mkFormat (fun v => be 8 (length v) ++ concat (map (enc F) v))
           (fun v => bounded (length v) /\ Forall (Enc F) v).
(* A set is a list whose adjacent elements increase strictly. *)
Definition fSet {A} (lt : A -> A -> Prop) (F : Format A) : Format (list A) :=
  mkFormat (enc (fList F)) (fun v => Enc (fList F) v /\ StrictlySorted lt v).
Definition by_enc {A} (F : Format A) (x y : A) : Prop := LexLt (enc F x) (enc F y).

(* A sum: the byte of the constructor number, then the arguments. A row gives
   the number, the kind of the arguments and the arguments. *)
Inductive Con := con (n : nat) {B : Type} (F : Format B) (args : B).
Definition fNoArgs : Format unit := mkFormat (fun _ => []) (fun _ => True).
Definition con0 (n : nat) : Con := con n fNoArgs tt.
Definition fSum {A} (row : A -> Con) : Format A :=
  mkFormat (fun v => match row v with con n F args => byte n :: enc F args end)
           (fun v => match row v with con _ F args => Enc F args end).

(* A record: the fields in order, each with its kind. T is the tuple of the
   fields, so a row without its first field is a row again. *)
Record Fields (A T : Type) := mkFields { tuple : A -> T; kinds : Format T }.
Arguments mkFields {A T} _ _.
Arguments tuple {A T} _ _.
Arguments kinds {A T} _.
Definition field {A B} (p : A -> B) (F : Format B) : Fields A B := mkFields p F.
Definition follow {A B T} (x : Fields A B) (r : Fields A T) : Fields A (B * T) :=
  mkFields (fun a => (tuple x a, tuple r a)) (fPair (kinds x) (kinds r)).
Definition fRow {A T} (r : Fields A T) : Format A := on (tuple r) (kinds r).

Declare Scope format_scope.
Delimit Scope format_scope with format.
Notation "F ** G" := (fPair F G) (at level 41, right associativity) : format_scope.
Notation "p ~> F" := (field p F) (at level 45, no associativity) : format_scope.
Notation "x ;; r" := (follow x r) (at level 46, right associativity) : format_scope.
Local Open Scope format_scope.

(* ---------- Sums without parameters of σ ---------- *)
Definition fBool : Format bool :=
  fSum (fun v => con0 match v with false => 0 | true => 1 end).
Definition fOption {A} (F : Format A) : Format (option A) :=
  fSum (fun v => match v with None => con0 0 | Some x => con 1 F x end).
Definition fPat {A} (F : Format A) : Format (Pat A) :=
  fSum (fun v => match v with Any => con0 0 | OneOf l => con 1 (fList F) l end).
Definition fAnchorStatus : Format AnchorStatus :=
  fSum (fun v => con0 match v with verified => 0 | candidate => 1 | unavailable => 2 end).
Definition fEffect : Format Effect :=
  fSum (fun v => con0 match v with AllowRule => 0 | DenyRule => 1 end).
Definition fOp : Format Op :=
  fSum (fun v => con0 match v with
    | citation => 0 | translation => 1 | derived_display => 2 | external_model => 3
    | ocr => 4 | acquisition => 5 | storage => 6 | index => 7 | discovery => 8
    | remote_view => 9 | export => 10 | log => 11 | debug => 12 | cache => 13
    | offline => 14 | redistribution => 15 end).
Definition fTSt : Format TStA := fSum (fun v => con0 match v with Unreviewed => 0 end).
Definition fKind : Format Kind :=
  fSum (fun v => match v with KQ => con0 0 | KT qr => con 1 sid qr | KX g => con 2 u64 g end).
Definition fReason : Format Reason :=
  fSum (fun v => con0 match v with
    | malformed_unit => 0 | invalid_snapshot => 1 | invalid_policy => 2
    | stale_policy => 3 | invalid_context => 4 | invalid_unit => 5
    | missing_entry => 6 | evidence_revoked => 7 | bad_span => 8
    | unverified_boundary => 9 | context_mismatch => 10 | permission_denied => 11
    | permission_unknown => 12 | permission_revoked => 13 | unverified_page => 14
    | unsupported_type => 15 | missing_basis => 16 | missing_payload => 17
    | missing_record => 18 | ambiguous_payload => 19 | ambiguous_record => 20
    | malformed_payload => 21 | malformed_response => 22 | bad_segmentation => 23
    | record_mismatch => 24 | invalid_record => 25 end).
Definition fEmpty : Format Empty_set :=
  mkFormat (fun v : Empty_set => match v with end) (fun v : Empty_set => match v with end).

(* ---------- Tags of the skeleton items ---------- *)
Definition tag_SQ : nat := 0.
Definition tag_ST : nat := 1.
Definition KnownTags : list nat := [tag_SQ; tag_ST].

(* ---------- X∖f: the tuples of the fields after the first one ---------- *)
Definition EntryRest : Type :=
  RevId * (option nat * (ObjId * (nat * (Text * (Text * (Text * (list nat * OriginId))))))).
Definition AnchorRest : Type :=
  RevId * (nat * (nat * (FacId * (PageIdx * (Text * (AnchorStatus * AnchorBasis)))))).
Definition PolicyRest : Type :=
  Time * (nat * (list Rule * (list (BasisId * Time) * (list (RevId * Time) *
    (list (EvId * Time) * (list (AnchorId * Time) * list AuthEntry)))))).
Definition RecordRest : Type :=
  Op * (SubjId * (RevId * (TerrId * (PurpId * (nat * (nat * (Lang * (option Digest *
    (ProvId * (ModelVer * (Digest * (Bytes * (Time * PolicyId))))))))))))).

(* ---------- Labels ---------- *)
Inductive Label :=
| LEntry | LAnchor | LManifest | LPolicy | LPepRecord | LSkeleton | LTPayload
| LQuote | LTranslation | LUnit | LInputO | LInputH | LInputRv | LPepSource.
Definition label_ds (m : Label) : string := (match m with
  | LEntry => "idris:e0:entry"
  | LAnchor => "idris:e0:anchor"
  | LManifest => "idris:e0:manifest"
  | LPolicy => "idris:e0:policy"
  | LPepRecord => "idris:e0:pep-record"
  | LSkeleton => "idris:e0:skeleton"
  | LTPayload => "idris:e0:tpayload"
  | LQuote => "idris:e0:quote"
  | LTranslation => "idris:e0:translation"
  | LUnit => "idris:e0:unit"
  | LInputO => "idris:e0:input-O"
  | LInputH => "idris:e0:input-H"
  | LInputRv => "idris:e0:input-Rv"
  | LPepSource => "idris:e0:pep-source"
  end)%string.
(* Labels of §15 whose types are given outside of this scheme. *)
Definition reserved_labels : list string :=
  ["idris:e0:pep-exec"; "idris:e0:input-X"; "idris:e0:request"; "idris:e0:signed-unit";
   "idris:e0:ext-id"; "idris:e0b:claim-t"; "idris:e0b:report"]%string.
Definition LabelTy (m : Label) : Type := match m with
  | LEntry => EntryRest
  | LAnchor => AnchorRest
  | LManifest => Manifest
  | LPolicy => PolicyRest
  | LPepRecord => RecordRest
  | LSkeleton => Bytes
  | LTPayload => Payload
  | LQuote => QuoteOut
  | LTranslation => TransOut
  | LUnit => Unit
  | LInputO => nat * list PepRecord
  | LInputH => nat * list Policy
  | LInputRv => nat * option Empty_set
  | LPepSource => RevId * (nat * (nat * Text))
  end.
Definition ascii_bytes (x : string) : Bytes :=
  map (fun a => byte (nat_of_ascii a)) (list_ascii_of_string x).
(* obj(m,·) for a label string and the kind of its value: the same area. *)
Definition fObj (n : nat) (ds : string) {A} (F : Format A) : Format A :=
  mkFormat (fun v => enc fBytes (ascii_bytes ds) ++ enc u64 n ++ enc F v) (Enc F).

(* ---------- The closed list of the types of C1–C3 ---------- *)
(* 18 records, the sums other than Option and Pat, SItem, the types under the
   labels. Option T, Pat T and lists are taken for any format of T. *)
Inductive Ty :=
| REntry | RBasis | RAnchor | RManifest | RRule | RAuthEntry | RPolicy | RContext
| RRawUnit | RPageRequest | RSk | RTP | RRecord | RSeg | RQuoteOut | RTransOut
| RItem | RHeader
| RBool | RAnchorStatus | REffect | ROp | RPageSt | RTSt | RKind | RDecision
| RUnit | RReason
| RSItem
| RUnder (m : Label).
Definition den (t : Ty) : Type := match t with
  | REntry => Entry | RBasis => AnchorBasis | RAnchor => Anchor | RManifest => Manifest
  | RRule => Rule | RAuthEntry => AuthEntry | RPolicy => Policy
  | RContext => RequestContext | RRawUnit => RawUnit | RPageRequest => PageRequest
  | RSk => Sk | RTP => TP | RRecord => PepRecord | RSeg => Seg | RQuoteOut => QuoteOut
  | RTransOut => TransOut | RItem => Item | RHeader => Header
  | RBool => bool | RAnchorStatus => AnchorStatus | REffect => Effect | ROp => Op
  | RPageSt => PageSt | RTSt => TStA | RKind => Kind | RDecision => Decision
  | RUnit => Unit | RReason => Reason
  | RSItem => SItem
  | RUnder m => LabelTy m
  end.

Section Scheme.
Variable s : Scheme.   (* ℓ = hash_bytes s *)
Definition dig : Format nat := mkFormat (be (hash_bytes s)) (bounded_digest s).
Definition did {tag} : Format (Id tag) := on id_nat dig.

(* ---------- Registry of the types ---------- *)
Definition entry_rest : Fields Entry EntryRest :=
  erev ~> did ;; rlen ~> fOption u64 ;; eobj ~> did ;; base ~> u64 ;; txt ~> fText ;;
  cl ~> fText ;; cr ~> fText ;; att ~> fList u64 ;; orig ~> did.
Definition fEntry : Format Entry := fRow (eid ~> did ;; entry_rest).
Definition fBasis : Format AnchorBasis :=
  fRow (method ~> u64 ;; reviewer ~> fOption sid ;; prov ~> did).
Definition anchor_rest : Fields Anchor AnchorRest :=
  arev ~> did ;; aoff ~> u64 ;; alen ~> u64 ;; fac ~> did ;; page ~> sid ;;
  label ~> fText ;; ast ~> fAnchorStatus ;; basis ~> fBasis.
Definition fAnchor : Format Anchor := fRow (aid ~> did ;; anchor_rest).
Definition fManifest : Format Manifest :=
  fRow (schema ~> u64 ;; entries ~> fSet (by_enc fEntry) fEntry ;;
        anchors ~> fSet (by_enc fAnchor) fAnchor).

Definition fRule : Format Rule :=
  fRow (rid ~> sid ;; eff ~> fEffect ;; rule_subj ~> fPat sid ;; rule_obj ~> fPat did ;;
        rule_ter ~> fPat sid ;; rule_pur ~> fPat sid ;; rule_op ~> fOp ;;
        rule_prv ~> fPat sid ;; rule_basis ~> sid ;; rule_from ~> u64 ;; rule_until ~> u64).
Definition fAuthEntry : Format AuthEntry :=
  fRow (auth_reviewer ~> sid ;; auth_key ~> did ;; auth_proto ~> did ;;
        auth_tl ~> fPat sid ;; auth_from ~> u64 ;; auth_until ~> u64 ;;
        auth_revoked ~> fOption u64).
Definition policy_rest : Fields Policy PolicyRest :=
  iss ~> u64 ;; ttl ~> u64 ;; rules ~> fList fRule ;; rvb ~> fList (sid ** u64) ;;
  rvo ~> fList (did ** u64) ;; rve ~> fList (did ** u64) ;; rva ~> fList (did ** u64) ;;
  auth ~> fList fAuthEntry.
Definition fPolicy : Format Policy := fRow (policy_id ~> did ;; policy_rest).

Definition fContext : Format RequestContext :=
  fRow (c_subj ~> sid ;; c_ter ~> sid ;; c_pur ~> sid ;; c_loc ~> sid ;;
        c_sel ~> fOption did).
Definition fPay : Format Payload := fList (sid ** fBytes).
Definition fRawUnit : Format RawUnit := fRow (sb ~> fBytes ;; pay ~> fPay).
Definition fPageRequest : Format PageRequest :=
  fRow (requested_fac ~> did ;; fallback ~> fBool).

(* The frame ⟨tag, pid, body⟩ of an item; pid is not repeated in the body. The
   body of a known kind is enc of the other fields, the body of SX is kept. *)
Definition fFrame : Format (nat * (PropId * Bytes)) := u64 ** sid ** fBytes.
Definition fSQBody : Format (EvId * (nat * (nat * option PageRequest))) :=
  did ** u64 ** u64 ** fOption fPageRequest.
Definition fSTBody : Format PropId := sid.
Definition fSItem : Format SItem := mkFormat
  (fun v => match v with
   | SQ pid ev off len preq => enc fFrame (tag_SQ, (pid, enc fSQBody (ev, (off, (len, preq)))))
   | ST pid qr => enc fFrame (tag_ST, (pid, enc fSTBody qr))
   | SX pid g body => enc fFrame (g, (pid, body))
   end)
  (fun v => match v with
   | SQ pid ev off len preq => Enc sid pid /\ Enc fSQBody (ev, (off, (len, preq)))
   | ST pid qr => Enc sid pid /\ Enc fSTBody qr
   | SX pid g body => Enc sid pid /\ Enc u64 g /\ ~ In g KnownTags /\ Enc fBytes body
   end).
Definition fSk : Format Sk := fRow (sk_uid ~> sid ;; sk_items ~> fList fSItem).
Definition fTP : Format TP := fRow (tp_proc ~> did ;; tp_tlang ~> sid).

Definition record_rest : Fields PepRecord RecordRest :=
  rec_op ~> fOp ;; rec_subj ~> sid ;; rec_obj ~> did ;; rec_ter ~> sid ;; rec_pur ~> sid ;;
  rec_aoff ~> u64 ;; rec_len ~> u64 ;; rec_tlang ~> sid ;; rec_gl ~> fOption did ;;
  rec_prov ~> sid ;; rec_mver ~> sid ;; rec_reqd ~> did ;; rec_resp ~> fBytes ;;
  rec_top ~> u64 ;; rec_ppid ~> did.
Definition fRecord : Format PepRecord := fRow (rec_id ~> did ;; record_rest).

Definition fSeg : Format Seg := fRow (seg_off ~> u64 ;; seg_len ~> u64 ;; seg_tgt ~> fText).
Definition fPageSt : Format PageSt :=
  fSum (fun v => match v with
    | NoClaim => con0 0
    | Verified f pages used => con 1 (did ** fList sid ** fSet AnchorLt did) (f, (pages, used))
    | TextOnly f => con 2 did f
    end).
Definition fQuoteOut : Format QuoteOut :=
  fRow (q_pid ~> sid ;; q_txt ~> fText ;; q_ev ~> did ;; q_off ~> u64 ;; q_len ~> u64 ;;
        q_rev ~> did ;; q_obj ~> did ;; q_orig ~> did ;; q_aoff ~> u64 ;; q_kid ~> did ;;
        q_ppid ~> did ;; q_page ~> fPageSt ;; q_vu ~> u64).
Definition fTransOut : Format TransOut :=
  fRow (tr_pid ~> sid ;; tr_qref ~> sid ;; tr_rev ~> did ;; tr_aoff ~> u64 ;;
        tr_len ~> u64 ;; tr_tlang ~> sid ;; tr_segs ~> fList fSeg ;; tr_st ~> fTSt ;;
        tr_rid ~> did ;; tr_prov ~> sid ;; tr_mver ~> sid ;; tr_gl ~> fOption did ;;
        tr_vu ~> u64).
Definition fDecision : Format Decision :=
  fSum (fun v => match v with
    | DQ q => con 0 fQuoteOut q | DT tr => con 1 fTransOut tr | DW why => con 2 fReason why end).
Definition fItem : Format Item :=
  fRow (item_pid ~> sid ;; item_kind ~> fKind ;; item_dec ~> fDecision).
Definition fHeader : Format Header :=
  fRow (h_uid ~> sid ;; h_kid ~> did ;; h_ppid ~> did ;; h_c ~> fContext ;; h_t ~> u64).
Definition fUnit : Format Unit :=
  fSum (fun v => match v with
    | UnitOk h items => con 0 (fHeader ** fList fItem) (h, items)
    | UnitW why => con 1 fReason why end).

(* ---------- Values under the labels, obj, digest ---------- *)
Definition label_fmt (m : Label) : Format (LabelTy m) :=
  match m return Format (LabelTy m) with
  | LEntry => kinds entry_rest
  | LAnchor => kinds anchor_rest
  | LManifest => fManifest
  | LPolicy => kinds policy_rest
  | LPepRecord => kinds record_rest
  | LSkeleton => fBytes
  | LTPayload => fPay
  | LQuote => fQuoteOut
  | LTranslation => fTransOut
  | LUnit => fUnit
  | LInputO => u64 ** fList fRecord
  | LInputH => u64 ** fList fPolicy
  | LInputRv => u64 ** fOption fEmpty
  | LPepSource => did ** u64 ** u64 ** fText
  end.
(* n is the number of the scheme. *)
Definition obj (n : nat) (m : Label) (v : LabelTy m) : Bytes :=
  enc (fObj n (label_ds m) (label_fmt m)) v.
(* The number d with BE_ℓ(d) = Hash(obj(m,v)); see Digest_codec. *)
Definition digest (Hash : Bytes -> Bytes) (n : nat) (m : Label) (v : LabelTy m) : nat :=
  be_value (Hash (obj n m v)).

Definition fmt (t : Ty) : Format (den t) :=
  match t return Format (den t) with
  | REntry => fEntry | RBasis => fBasis | RAnchor => fAnchor | RManifest => fManifest
  | RRule => fRule | RAuthEntry => fAuthEntry | RPolicy => fPolicy | RContext => fContext
  | RRawUnit => fRawUnit | RPageRequest => fPageRequest | RSk => fSk | RTP => fTP
  | RRecord => fRecord | RSeg => fSeg | RQuoteOut => fQuoteOut | RTransOut => fTransOut
  | RItem => fItem | RHeader => fHeader
  | RBool => fBool | RAnchorStatus => fAnchorStatus | REffect => fEffect | ROp => fOp
  | RPageSt => fPageSt | RTSt => fTSt | RKind => fKind | RDecision => fDecision
  | RUnit => fUnit | RReason => fReason
  | RSItem => fSItem
  | RUnder m => label_fmt m
  end.

(* ---------- Conditions on the parameters ---------- *)
Definition NumberOk (n : nat) : Prop := bounded n.
Definition FrameFits : Prop := bounded (2 * hash_bytes s + 18).
Definition HashOk (Hash : Bytes -> Bytes) : Prop :=
  forall b, length (Hash b) = hash_bytes s.
(* The condition on ℓ concerns only the types with the frame of an item. *)
Definition Fits (t : Ty) : Prop :=
  match t with RSItem | RSk => FrameFits | _ => True end.
End Scheme.

(* ---------- The laws ---------- *)
Section Laws.
Context {A : Type} (F : Format A).
Definition C1 (dec : Bytes -> option A) : Prop :=
  forall v, Enc F v -> dec (enc F v) = Some v.
Definition C2 (dec : Bytes -> option A) : Prop :=
  forall b v, dec b = Some v -> Enc F v /\ enc F v = b.
Definition C3 : Prop :=
  forall v w r r', Enc F v -> Enc F w -> enc F v ++ r = enc F w ++ r' -> v = w /\ r = r'.
(* Reading from the start of a string, with the remainder. *)
Definition C1r (prs : Bytes -> option (A * Bytes)) : Prop :=
  forall v r, Enc F v -> prs (enc F v ++ r) = Some (v, r).
Definition C5 (O : StrictOrder A) : Prop :=
  forall x y, Enc F x -> Enc F y -> (order_lt O x y <-> LexLt (enc F x) (enc F y)).
Definition Lawful : Prop := (exists dec, C1 dec /\ C2 dec) /\ C3.
End Laws.

(* C1–C3 for every type of the list. The condition on ℓ is a premise of C1 and
   C1r through Fits, that is for SItem and Sk: these laws are about a given
   reader, and a reader that takes the body of an item by the length in its
   frame needs it. C2 and C3 have no condition. *)
Definition C1_codec (s : Scheme) (dec : forall t, Bytes -> option (den t)) : Prop :=
  forall t, Fits s t -> C1 (fmt s t) (dec t).
Definition C2_codec (s : Scheme) (dec : forall t, Bytes -> option (den t)) : Prop :=
  forall t, C2 (fmt s t) (dec t).
Definition C3_codec (s : Scheme) : Prop := forall t, C3 (fmt s t).
Definition C1r_codec (s : Scheme) (prs : forall t, Bytes -> option (den t * Bytes)) : Prop :=
  forall t, Fits s t -> C1r (fmt s t) (prs t).
(* Option T, Pat T and lists for any T that has the laws. *)
Definition Lawful_over : Prop := forall A (F : Format A), Lawful F ->
  Lawful (fOption F) /\ Lawful (fPat F) /\ Lawful (fList F).

(* C4 for a list L of labels; the conclusion is the equality of the pairs
   ⟨label, value⟩. *)
Definition C4_for {L : Type} (ds : L -> string) (T : L -> Type)
    (F : forall m, Format (T m)) (n : nat) : Prop :=
  forall m m' (v : T m) (v' : T m'), Enc (F m) v -> Enc (F m') v' ->
    enc (fObj n (ds m) (F m)) v = enc (fObj n (ds m') (F m')) v' ->
    existT T m v = existT T m' v'.
Definition C4 (s : Scheme) (n : nat) : Prop := C4_for label_ds LabelTy (label_fmt s) n.
(* Any list of different labels, the types of which have C3. A label is written
   as Bytes, so its length is in u64; for the 14 labels this holds by their
   length. *)
Definition C4_any : Prop :=
  forall (L : Type) (ds : L -> string) (T : L -> Type) (F : forall m, Format (T m)) n,
    (forall m m', ds m = ds m' -> m = m') -> (forall m, Enc fBytes (ascii_bytes (ds m))) ->
    (forall m, C3 (F m)) -> C4_for ds T F n.
(* A reader of obj(m,·): C1, C2 and no value for an object with another label
   or with another number of the scheme. The content of such an object is a
   value of any type in any format, since the reserved labels and the other
   schemes have their own tables. The length of the other label is in u64, as
   in C4_any. Only the refusal of another number needs the condition on n, for
   both numbers: 8 bytes tell them apart only in u64. *)
Definition Obj_codec (s : Scheme) (n : nat) (dec : forall m, Bytes -> option (LabelTy m)) : Prop :=
  forall m, C1 (fObj n (label_ds m) (label_fmt s m)) (dec m) /\
    C2 (fObj n (label_ds m) (label_fmt s m)) (dec m) /\
    (forall n' ds A (G : Format A) v, ds <> label_ds m -> Enc fBytes (ascii_bytes ds) ->
       dec m (enc (fObj n' ds G) v) = None) /\
    (forall n' A (G : Format A) v, n' <> n -> NumberOk n -> NumberOk n' ->
       dec m (enc (fObj n' (label_ds m) G) v) = None).
(* digest(m,v) is the d with BE_ℓ(d) = Hash(obj(m,v)). *)
Definition Digest_codec (s : Scheme) (n : nat) : Prop := forall Hash, HashOk s Hash ->
  forall m (v : LabelTy m), Enc (dig s) (digest s Hash n m v) /\
    enc (dig s) (digest s Hash n m v) = Hash (obj s n m v).

(* The types of C5: u64 and dig, as numbers and as identifiers; their pairs
   are ordered by LexOrder. *)
Inductive Ordered := OU64 | ODig | OSid (tag : IdTag) | ODid (tag : IdTag).
Definition ordered_ty (o : Ordered) : Type :=
  match o with OU64 | ODig => nat | OSid tag | ODid tag => Id tag end.
Definition ordered_by (o : Ordered) : StrictOrder (ordered_ty o) :=
  match o return StrictOrder (ordered_ty o) with
  | OU64 | ODig => NatOrder | OSid tag | ODid tag => IdOrder tag end.
Definition ordered_fmt (s : Scheme) (o : Ordered) : Format (ordered_ty o) :=
  match o return Format (ordered_ty o) with
  | OU64 => u64 | ODig => dig s | OSid _ => sid | ODid _ => did s end.
Definition C5_codec (s : Scheme) : Prop :=
  (forall o, C5 (ordered_fmt s o) (ordered_by o)) /\
  (forall o o', C5 (ordered_fmt s o ** ordered_fmt s o')
                   (LexOrder (ordered_by o) (ordered_by o'))).

(* ---------- Encodability of the output ---------- *)
Definition EncParams (p : GateParams) : Prop :=
  let s := gp_scheme p in
  (forall m, Enc (did s) (gp_kid p m)) /\
  (forall b sk, gp_dec_sk p b = Some sk -> Enc (fSk s) sk) /\
  (forall b tp, gp_dec_tp p b = Some tp -> Enc (fTP s) tp) /\
  (forall b gs, gp_parseT p b = Some gs -> Enc (fList fSeg) gs).

(* The premises of §15 and Enc of an arbitrary V. ENC is
   forall p e u, R_ENC p e u (gate_a p e u). *)
Definition R_ENC (p : GateParams) (e : Env) (u : RawUnit) (V : Unit) : Prop :=
  let s := gp_scheme p in
  EncParams p ->
  Enc (fManifest s) (env_m e) -> Enc (fPolicy s) (env_policy e) ->
  Enc (fList (fPolicy s)) (env_h e) -> Enc (fList (fRecord s)) (env_o e) ->
  Enc (fContext s) (env_c e) -> Enc u64 (env_t e) -> Enc fRawUnit u ->
  Enc (fUnit s) V.
(* The stronger form with the three premises that are used. *)
Definition R_ENC3 (p : GateParams) (e : Env) (V : Unit) : Prop :=
  let s := gp_scheme p in
  (forall m, Enc (did s) (gp_kid p m)) ->
  (forall b gs g, gp_parseT p b = Some gs -> In g gs -> bounded (utf8len (seg_tgt g))) ->
  (forall r, In r (env_o e) -> Enc (fRecord s) r) ->
  Enc (fUnit s) V.

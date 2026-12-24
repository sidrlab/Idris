(* Independent final review of W11 at 96e73178828b7748bac425b7e263e31d5d25f9e5.
   Regression, not a W11 module. The bytes and the area of the output are written
   here once more, by hand from CODEC.md and Def. 15.2 of A1-r5, without the
   combinators of CodecSpec, and ENC is restated on them. Then: the laws compose
   from the bytes of all inputs to the bytes of the output, with separate limits
   for the skeleton and for T; runs at ℓ = 0 and ℓ = 32; NV-DEC for every scheme
   with ℓ ≥ 1; C4 as two equalities; every unknown number of a constructor. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg TextRefl GenericSpec
  GenericRefl AdmissibleA GateA NonVacuitySpec NonVacuityA CodecSpec CodecAlg CodecRefl
  CodecTypesAlg CodecTypesRefl TheoremsCodec TheoremsObj TheoremsArea TheoremsEnc
  TheoremsEncT.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- Bytes as numbers ---------- *)
(* BE_k(x) by the weights of the places; the place 0 is the most significant. *)
Definition digits (k x : nat) : list nat :=
  map (fun i => x / 256 ^ (k - 1 - i) mod 256) (seq 0 k).
Theorem be_digits : forall k x, map byte_nat (be k x) = digits k x.
Proof.
  induction k as [|k IH]; intro x; [reflexivity|].
  cbn [be]. rewrite map_app, IH. unfold digits. rewrite seq_S, map_app. cbn [map].
  rewrite byte_val. replace (S k - 1 - (0 + k)) with 0 by lia.
  rewrite Nat.pow_0_r, Nat.div_1_r. f_equal.
  apply map_ext_in. intros i I. apply in_seq in I.
  replace (S k - 1 - i) with (S (k - 1 - i)) by lia.
  now rewrite Nat.pow_succ_r', Nat.Div0.div_div.
Qed.

(* ---------- The bytes of the output, from the tables of CODEC.md ---------- *)
Definition sc (c : nat) : list nat :=
  if c <? 128 then [c]
  else if c <? 2048 then [192 + c / 64; 128 + c mod 64]
  else if c <? 65536 then [224 + c / 4096; 128 + (c / 64) mod 64; 128 + c mod 64]
  else [(240 + c / 262144) mod 256; 128 + (c / 4096) mod 64; 128 + (c / 64) mod 64;
        128 + c mod 64].
Lemma m64 x : x mod 64 < 64. Proof. apply Nat.mod_upper_bound. discriminate. Qed.
Lemma sc_bytes c : map byte_nat (utf8_scalar c) = sc c.
Proof.
  unfold utf8_scalar, sc. change (2 ^ 6) with 64. change (2 ^ 12) with 4096.
  change (2 ^ 18) with 262144.
  pose proof (m64 c). pose proof (m64 (c / 64)). pose proof (m64 (c / 4096)).
  destruct (Nat.ltb_spec c 128); [cbn [map]; now rewrite byte_small by lia|].
  destruct (Nat.ltb_spec c 2048) as [L|_].
  { cbn [map]. assert (c / 64 < 32) by (apply Nat.Div0.div_lt_upper_bound; lia).
    now rewrite !byte_small by lia. }
  destruct (Nat.ltb_spec c 65536) as [L|_].
  { cbn [map]. assert (c / 4096 < 16).
    { apply Nat.Div0.div_lt_upper_bound. exact L. }
    now rewrite !byte_small by lia. }
  cbn [map]. rewrite byte_val. now rewrite !byte_small by lia.
Qed.

Section Wire.
Variable ell : nat.
Definition U (x : nat) := digits 8 x.
Definition D (x : nat) := digits ell x.
Definition Tx (x : Text) := U (utf8len x) ++ flat_map sc x.
Definition Ls {A} (f : A -> list nat) (l : list A) := U (length l) ++ flat_map f l.
Definition Op' {A} (f : A -> list nat) (o : option A) :=
  match o with None => [0] | Some x => 1 :: f x end.
Definition u {tag} (i : Id tag) := U (id_nat i).
Definition d {tag} (i : Id tag) := D (id_nat i).
Definition b_ctx (c : RequestContext) :=
  u (c_subj c) ++ u (c_ter c) ++ u (c_pur c) ++ u (c_loc c) ++ Op' d (c_sel c).
Definition b_head (h : Header) :=
  u (h_uid h) ++ d (h_kid h) ++ d (h_ppid h) ++ b_ctx (h_c h) ++ U (h_t h).
Definition b_page (p : PageSt) := match p with
  | NoClaim => [0]
  | Verified f ps ids => 1 :: d f ++ Ls u ps ++ Ls d ids
  | TextOnly f => 2 :: d f end.
Definition b_quote (q : QuoteOut) :=
  u (q_pid q) ++ Tx (q_txt q) ++ d (q_ev q) ++ U (q_off q) ++ U (q_len q) ++ d (q_rev q) ++
  d (q_obj q) ++ d (q_orig q) ++ U (q_aoff q) ++ d (q_kid q) ++ d (q_ppid q) ++
  b_page (q_page q) ++ U (q_vu q).
Definition b_seg (g : Seg) := U (seg_off g) ++ U (seg_len g) ++ Tx (seg_tgt g).
Definition b_trans (x : TransOut) :=
  u (tr_pid x) ++ u (tr_qref x) ++ d (tr_rev x) ++ U (tr_aoff x) ++ U (tr_len x) ++
  u (tr_tlang x) ++ Ls b_seg (tr_segs x) ++ [0] ++ d (tr_rid x) ++ u (tr_prov x) ++
  u (tr_mver x) ++ Op' d (tr_gl x) ++ U (tr_vu x).
Definition b_kind (k : Kind) := match k with
  | KQ => [0] | KT q => 1 :: u q | KX g => 2 :: U g end.
(* The place of the reason in the row Reason of CODEC.md. *)
Definition reasons : list Reason :=
  [malformed_unit; invalid_snapshot; invalid_policy; stale_policy; invalid_context;
   invalid_unit; missing_entry; evidence_revoked; bad_span; unverified_boundary;
   context_mismatch; permission_denied; permission_unknown; permission_revoked;
   unverified_page; unsupported_type; missing_basis; missing_payload; missing_record;
   ambiguous_payload; ambiguous_record; malformed_payload; malformed_response;
   bad_segmentation; record_mismatch; invalid_record].
Definition is_reason (w : Reason) (n : nat) : Prop := nth_error reasons n = Some w.
Inductive b_dec : Decision -> list nat -> Prop :=
| B_DQ q : b_dec (DQ q) (0 :: b_quote q)
| B_DT x : b_dec (DT x) (1 :: b_trans x)
| B_DW w n : is_reason w n -> b_dec (DW w) [2; n].
Inductive b_items : list Item -> list nat -> Prop :=
| B_nil : b_items [] []
| B_cons it l x y : b_dec (item_dec it) x -> b_items l y ->
    b_items (it :: l) ((u (item_pid it) ++ b_kind (item_kind it) ++ x) ++ y).
Inductive b_unit : Unit -> list nat -> Prop :=
| B_ok h l x : b_items l x -> b_unit (UnitOk h l) (0 :: b_head h ++ U (length l) ++ x)
| B_w w n : is_reason w n -> b_unit (UnitW w) [1; n].
End Wire.

(* The candidate writes the same bytes for every value, inside and outside of Enc. *)
Section Same.
Variable s : Scheme.
Local Abbreviation ell := (hash_bytes s).
Lemma n_app (x y : Bytes) : map byte_nat (x ++ y) = map byte_nat x ++ map byte_nat y.
Proof. apply map_app. Qed.
Lemma one n x : n < 256 -> map byte_nat (byte n :: x) = n :: map byte_nat x.
Proof. intro H. cbn [map]. now rewrite byte_small. Qed.
Lemma tx_same x : map byte_nat (enc fText x) = Tx x.
Proof.
  cbn [enc fText]. rewrite n_app, be_digits. unfold Tx, U. f_equal.
  unfold utf8. induction x as [|c x IH]; [reflexivity|]. cbn [map concat flat_map].
  now rewrite n_app, IH, sc_bytes.
Qed.
Lemma ls_same {A} (F : Format A) f l : (forall x, map byte_nat (enc F x) = f x) ->
  map byte_nat (enc (fList F) l) = Ls f l.
Proof.
  intro H. cbn [enc fList]. rewrite n_app, be_digits. unfold Ls, U. f_equal.
  induction l as [|x l IH]; [reflexivity|]. cbn [map concat flat_map].
  now rewrite n_app, IH, H.
Qed.
Lemma u_same tag (i : Id tag) : map byte_nat (enc sid i) = u i.
Proof. exact (be_digits 8 _). Qed.
Lemma d_same tag (i : Id tag) : map byte_nat (enc (did s) i) = d ell i.
Proof. exact (be_digits ell _). Qed.
Lemma op_same tag (o : option (Id tag)) :
  map byte_nat (enc (fOption (did s)) o) = Op' (d ell) o.
Proof.
  destruct o as [x|]; cbn [enc fOption fSum con0]; rewrite one by lia; [|reflexivity].
  now rewrite d_same.
Qed.
Lemma ctx_same c : map byte_nat (enc (fContext s) c) = b_ctx ell c.
Proof.
  change (enc (fContext s) c) with (enc sid (c_subj c) ++ enc sid (c_ter c) ++
    enc sid (c_pur c) ++ enc sid (c_loc c) ++ enc (fOption (did s)) (c_sel c)).
  now rewrite !n_app, !u_same, op_same.
Qed.
Lemma head_same h : map byte_nat (enc (fHeader s) h) = b_head ell h.
Proof.
  change (enc (fHeader s) h) with (enc sid (h_uid h) ++ enc (did s) (h_kid h) ++
    enc (did s) (h_ppid h) ++ enc (fContext s) (h_c h) ++ be 8 (h_t h)).
  now rewrite !n_app, u_same, !d_same, ctx_same, be_digits.
Qed.
Lemma page_same p : map byte_nat (enc (fPageSt s) p) = b_page ell p.
Proof.
  destruct p as [|f ps ids|f]; cbn [enc fPageSt fSum con0 b_page].
  - now rewrite one by lia.
  - rewrite one by lia. cbn [enc fPair fst snd]. rewrite !n_app, d_same.
    rewrite (ls_same sid u ps) by apply u_same.
    change (enc (fSet AnchorLt (did s)) ids) with (enc (fList (@did s AnchorTag)) ids).
    now rewrite (ls_same (did s) (d ell) ids) by apply d_same.
  - rewrite one by lia. now rewrite d_same.
Qed.
Lemma quote_same q : map byte_nat (enc (fQuoteOut s) q) = b_quote ell q.
Proof.
  change (enc (fQuoteOut s) q) with (enc sid (q_pid q) ++ enc fText (q_txt q) ++
    enc (did s) (q_ev q) ++ be 8 (q_off q) ++ be 8 (q_len q) ++ enc (did s) (q_rev q) ++
    enc (did s) (q_obj q) ++ enc (did s) (q_orig q) ++ be 8 (q_aoff q) ++
    enc (did s) (q_kid q) ++ enc (did s) (q_ppid q) ++ enc (fPageSt s) (q_page q) ++
    be 8 (q_vu q)).
  now rewrite !n_app, u_same, tx_same, !d_same, page_same, !be_digits.
Qed.
Lemma seg_same g : map byte_nat (enc fSeg g) = b_seg g.
Proof.
  change (enc fSeg g) with (be 8 (seg_off g) ++ be 8 (seg_len g) ++ enc fText (seg_tgt g)).
  now rewrite !n_app, tx_same, !be_digits.
Qed.
Lemma trans_same x : map byte_nat (enc (fTransOut s) x) = b_trans ell x.
Proof.
  change (enc (fTransOut s) x) with (enc sid (tr_pid x) ++ enc sid (tr_qref x) ++
    enc (did s) (tr_rev x) ++ be 8 (tr_aoff x) ++ be 8 (tr_len x) ++ enc sid (tr_tlang x) ++
    enc (fList fSeg) (tr_segs x) ++ enc fTSt (tr_st x) ++ enc (did s) (tr_rid x) ++
    enc sid (tr_prov x) ++ enc sid (tr_mver x) ++ enc (fOption (did s)) (tr_gl x) ++
    be 8 (tr_vu x)).
  rewrite !n_app, !u_same, !d_same, op_same, !be_digits, (ls_same fSeg b_seg) by apply seg_same.
  destruct (tr_st x). cbn [enc fTSt fSum con0]. now rewrite one by lia.
Qed.
Lemma kind_same k : map byte_nat (enc fKind k) = b_kind k.
Proof.
  destruct k as [|q|g]; cbn [enc fKind fSum con0 b_kind]; rewrite one by lia;
    [reflexivity|now rewrite u_same|]. f_equal. exact (be_digits 8 g).
Qed.
Lemma reason_same w : exists n, is_reason w n /\ map byte_nat (enc fReason w) = [n].
Proof.
  destruct w; cbn [enc fReason fSum con0];
    match goal with |- context [byte ?n] => exists n; split; [reflexivity|now rewrite one by lia] end.
Qed.
Lemma dec_same x : b_dec ell x (map byte_nat (enc (fDecision s) x)).
Proof.
  destruct x as [q|t|w]; cbn [enc fDecision fSum]; rewrite one by lia.
  - rewrite quote_same. constructor.
  - rewrite trans_same. constructor.
  - destruct (reason_same w) as (n & R & ->). now constructor.
Qed.
Theorem unit_same : forall v, b_unit ell v (map byte_nat (enc (fUnit s) v)).
Proof.
  intros [h l|w]; cbn [enc fUnit fSum]; rewrite one by lia.
  - cbn [enc fPair fst snd fList]. rewrite !n_app, head_same, be_digits. constructor.
    induction l as [|it l IH]; cbn [map concat]; [constructor|]. rewrite n_app.
    change (enc (fItem s) it) with (enc sid (item_pid it) ++ enc fKind (item_kind it) ++
      enc (fDecision s) (item_dec it)).
    rewrite !n_app, u_same, kind_same. constructor; [apply dec_same|exact IH].
  - destruct (reason_same w) as (n & R & ->). now constructor.
Qed.

(* ---------- The area of the output, from Def. 15.2 ---------- *)
Definition w (n : nat) := n < 2 ^ 64.
Definition wd (n : nat) := n < 2 ^ (8 * ell).
Definition wi {tag} (i : Id tag) := w (id_nat i).
Definition wh {tag} (i : Id tag) := wd (id_nat i).
Definition wo {tag} (o : option (Id tag)) := forall i, o = Some i -> wh i.
Definition tx (x : Text) := (forall c, In c x -> c < 1114112 /\ ~ 55296 <= c <= 57343) /\ w (utf8len x).
Definition a_page (p : PageSt) := match p with
  | NoClaim => True | TextOnly f => wh f
  | Verified f ps ids => wh f /\ w (length ps) /\ (forall g, In g ps -> wi g) /\
      w (length ids) /\ (forall i, In i ids -> wh i) /\
      forall i x y, nth_error ids i = Some x -> nth_error ids (S i) = Some y ->
        id_nat x < id_nat y end.
Definition a_quote (q : QuoteOut) :=
  wi (q_pid q) /\ tx (q_txt q) /\ wh (q_ev q) /\ w (q_off q) /\ w (q_len q) /\ wh (q_rev q) /\
  wh (q_obj q) /\ wh (q_orig q) /\ w (q_aoff q) /\ wh (q_kid q) /\ wh (q_ppid q) /\
  a_page (q_page q) /\ w (q_vu q).
Definition a_trans (x : TransOut) :=
  wi (tr_pid x) /\ wi (tr_qref x) /\ wh (tr_rev x) /\ w (tr_aoff x) /\ w (tr_len x) /\
  wi (tr_tlang x) /\ w (length (tr_segs x)) /\
  (forall g, In g (tr_segs x) -> w (seg_off g) /\ w (seg_len g) /\ tx (seg_tgt g)) /\
  wh (tr_rid x) /\ wi (tr_prov x) /\ wi (tr_mver x) /\ wo (tr_gl x) /\ w (tr_vu x).
Definition a_item (it : Item) := wi (item_pid it) /\
  match item_kind it with KQ => True | KT q => wi q | KX g => w g end /\
  match item_dec it with DQ q => a_quote q | DT x => a_trans x | DW _ => True end.
Definition a_unit (v : Unit) := match v with
  | UnitW _ => True
  | UnitOk h l => (wi (h_uid h) /\ wh (h_kid h) /\ wh (h_ppid h) /\
      (wi (c_subj (h_c h)) /\ wi (c_ter (h_c h)) /\ wi (c_pur (h_c h)) /\
       wi (c_loc (h_c h)) /\ wo (c_sel (h_c h))) /\ w (h_t h)) /\
      w (length l) /\ forall it, In it l -> a_item it end.

Lemma tx_area x : Enc fText x <-> tx x.
Proof. cbn [Enc fText]. unfold valid. rewrite Forall_forall. reflexivity. Qed.
Lemma op_area tag (o : option (Id tag)) : Enc (fOption (did s)) o <-> wo o.
Proof.
  destruct o as [i|]; unfold wo; [|split; [discriminate|intros _; exact I]].
  split; [intros H j E; now injection E as <-|intro H; exact (H i eq_refl)].
Qed.
Lemma page_area p : Enc (fPageSt s) p <-> a_page p.
Proof.
  destruct p as [|f ps ids|f]; [now split| |reflexivity].
  assert (H : Enc (fPageSt s) (Verified f ps ids) <-> wh f /\
    (w (length ps) /\ Forall (Enc sid) ps) /\
    ((w (length ids) /\ Forall (Enc (did s)) ids) /\ StrictlySorted AnchorLt ids)) by reflexivity.
  rewrite H, !Forall_forall, StrictlySorted_index. cbn [a_page]. unfold AnchorLt.
  split.
  - intros (A & (B & C) & (E & F) & G). now repeat split.
  - intros (A & B & C & E & F & G). now repeat split.
Qed.
Lemma quote_area q : Enc (fQuoteOut s) q <-> a_quote q.
Proof.
  assert (H : Enc (fQuoteOut s) q <-> wi (q_pid q) /\ Enc fText (q_txt q) /\ wh (q_ev q) /\
    w (q_off q) /\ w (q_len q) /\ wh (q_rev q) /\ wh (q_obj q) /\ wh (q_orig q) /\
    w (q_aoff q) /\ wh (q_kid q) /\ wh (q_ppid q) /\ Enc (fPageSt s) (q_page q) /\
    w (q_vu q)) by reflexivity.
  now rewrite H, tx_area, page_area.
Qed.
Lemma trans_area x : Enc (fTransOut s) x <-> a_trans x.
Proof.
  assert (H : Enc (fTransOut s) x <-> wi (tr_pid x) /\ wi (tr_qref x) /\ wh (tr_rev x) /\
    w (tr_aoff x) /\ w (tr_len x) /\ wi (tr_tlang x) /\
    (w (length (tr_segs x)) /\ Forall (Enc fSeg) (tr_segs x)) /\ Enc fTSt (tr_st x) /\
    wh (tr_rid x) /\ wi (tr_prov x) /\ wi (tr_mver x) /\ Enc (fOption (did s)) (tr_gl x) /\
    w (tr_vu x)) by reflexivity.
  assert (G : Forall (Enc fSeg) (tr_segs x) <-> forall g, In g (tr_segs x) ->
    w (seg_off g) /\ w (seg_len g) /\ tx (seg_tgt g)).
  { rewrite Forall_forall. split; intros K g J; specialize (K g J).
    - destruct K as (K1 & K2 & K3). split; [exact K1|]. split; [exact K2|now apply tx_area].
    - destruct K as (K1 & K2 & K3). split; [exact K1|]. split; [exact K2|now apply tx_area]. }
  assert (T : Enc fTSt (tr_st x)) by now destruct (tr_st x).
  rewrite H, G, op_area. unfold a_trans. tauto.
Qed.
Lemma item_area it : Enc (fItem s) it <-> a_item it.
Proof.
  assert (H : Enc (fItem s) it <-> wi (item_pid it) /\ Enc fKind (item_kind it) /\
    Enc (fDecision s) (item_dec it)) by reflexivity.
  assert (K : Enc fKind (item_kind it) <->
    match item_kind it with KQ => True | KT q => wi q | KX g => w g end)
    by (destruct (item_kind it); reflexivity).
  assert (E : Enc (fDecision s) (item_dec it) <->
    match item_dec it with DQ q => a_quote q | DT x => a_trans x | DW _ => True end)
    by (destruct (item_dec it); [apply quote_area|apply trans_area|reflexivity]).
  now rewrite H, K, E.
Qed.
Theorem unit_area : forall v, Enc (fUnit s) v <-> a_unit v.
Proof.
  intros [h l|r]; [|reflexivity].
  assert (H : Enc (fUnit s) (UnitOk h l) <-> (wi (h_uid h) /\ wh (h_kid h) /\ wh (h_ppid h) /\
    (wi (c_subj (h_c h)) /\ wi (c_ter (h_c h)) /\ wi (c_pur (h_c h)) /\ wi (c_loc (h_c h)) /\
     Enc (fOption (did s)) (c_sel (h_c h))) /\ w (h_t h)) /\
    (w (length l) /\ Forall (Enc (fItem s)) l)) by reflexivity.
  rewrite H, op_area, Forall_forall. cbn [a_unit].
  split; intros (A & B & C); (split; [exact A|split; [exact B|]]); intros it J;
    now apply item_area, C.
Qed.
End Same.

(* ENC on the area written above, for gate_a and with the premises that are used. *)
Theorem ENC_direct : forall p e u, let s := gp_scheme p in
  (forall m, id_nat (gp_kid p m) < 2 ^ (8 * hash_bytes s)) ->
  (forall b gs g, gp_parseT p b = Some gs -> In g gs -> utf8len (seg_tgt g) < 2 ^ 64) ->
  (forall r, In r (env_o e) -> Enc (fRecord s) r) ->
  a_unit s (gate_a p e u).
Proof. intros p e u s K G O. apply unit_area. exact (ENC3_holds p e u K G O). Qed.

(* ---------- C4 as two equalities ---------- *)
Lemma label_dec (m m' : Label) : {m = m'} + {m <> m'}.
Proof. decide equality. Defined.
Theorem C4_two : forall s n m m' v v',
  Enc (label_fmt s m) v -> Enc (label_fmt s m') v' -> obj s n m v = obj s n m' v' ->
  exists E : m = m', eq_rect m LabelTy v m' E = v'.
Proof.
  intros s n m m' v v' K K' E. pose proof (C4_holds s n m m' v v' K K' E) as X.
  exists (f_equal (@projT1 _ _) X).
  exact (match X as X0 in _ = y
           return eq_rect m LabelTy v (projT1 y) (f_equal (@projT1 _ _) X0) = projT2 y
         with eq_refl => eq_refl end).
Qed.
Corollary C4_same_label : forall s n m v v', Enc (label_fmt s m) v ->
  Enc (label_fmt s m) v' -> obj s n m v = obj s n m v' -> v = v'.
Proof.
  intros s n m v v' K K' E. destruct (C4_two s n m m v v' K K' E) as [Q <-].
  now rewrite <- (Eqdep_dec.eq_rect_eq_dec label_dec).
Qed.

(* ---------- From the bytes of the inputs to the bytes of the output ---------- *)
Definition limited {A} (lim : Bytes -> bool) (f : Bytes -> option A) (b : Bytes) : option A :=
  if lim b then f b else None.
(* codec_gate of the candidate has one limit for both decoders; here they differ. *)
Definition two_limits (s : Scheme) (n nmax : nat) (g : gbw_type) (Hash : Bytes -> Bytes)
    (lim lim' : Bytes -> bool) (parseT : Bytes -> option (list Seg)) : GateParams :=
  mkGateParams s nmax g (limited lim (dec (prs s RSk))) (limited lim' (dec (prs s RTP))) parseT
    (fun m => mkId (digest s Hash n LManifest m)).
Theorem from_bytes : forall s n nmax g Hash lim lim' parseT, HashOk s Hash ->
  (forall b gs, parseT b = Some gs -> Enc (fList fSeg) gs) ->
  let p := two_limits s n nmax g Hash lim lim' parseT in
  forall bM bP bH bO bC bT bU M Pi c t u zh H zo O,
    dec (prs s RManifest) bM = Some M -> dec (prs s RPolicy) bP = Some Pi ->
    dec (prs s (RUnder LInputH)) bH = Some (zh, H) ->
    dec (prs s (RUnder LInputO)) bO = Some (zo, O) ->
    dec (prs s RContext) bC = Some c -> dec (pNat 8) bT = Some t ->
    dec (prs s RRawUnit) bU = Some u ->
    let out := gate_a p (mkEnv M Pi H O c t) u in
    Premises p (mkEnv M Pi H O c t) u /\ a_unit s out /\
    dec (prs s RUnit) (enc (fmt s RUnit) out) = Some out /\
    forall b, dec (prs s RUnit) b = Some out -> b = enc (fmt s RUnit) out.
Proof.
  intros s n nmax g Hash lim lim' parseT Hh HT p bM bP bH bO bC bT bU M Pi c t u0 zh H zo O
    E1 E2 E3 E4 E5 E6 E7 out.
  assert (PR : Premises p (mkEnv M Pi H O c t) u0).
  { split; [split; [|split; [|split; [|exact HT]]]|].
    - intro m. exact (proj1 (Digest_holds s n Hash Hh LManifest m)).
    - intros b sk E. cbn in E. unfold limited in E. destruct (lim b); [|discriminate E].
      exact (proj1 (C2_holds s RSk b sk E)).
    - intros b tp E. cbn in E. unfold limited in E. destruct (lim' b); [|discriminate E].
      exact (proj1 (C2_holds s RTP b tp E)).
    - split; [exact (proj1 (C2_holds s _ _ _ E1))|].
      split; [exact (proj1 (C2_holds s _ _ _ E2))|].
      split; [exact (proj2 (proj1 (C2_holds s _ _ _ E3)))|].
      split; [exact (proj2 (proj1 (C2_holds s _ _ _ E4)))|].
      split; [exact (proj1 (C2_holds s _ _ _ E5))|].
      split; [exact (proj1 (dec_c2 _ _ (proj2 (laws_u64 True)) _ _ E6))|].
      exact (proj1 (C2_holds s _ _ _ E7)). }
  split; [exact PR|]. split.
  { apply unit_area. exact (proj1 (premises_enc p _ _ _) (ENC_holds p _ _) PR). }
  split; [exact (output_read p _ _ PR)|]. intros b E. symmetry. exact (proj2 (C2_holds s RUnit _ _ E)).
Qed.

(* ---------- Runs at ℓ = 0 and ℓ = 32 ---------- *)
Lemma w64 n : (N.of_nat n < 2 ^ 64)%N -> bounded n.
Proof.
  intro H. unfold bounded, bounded_width.
  assert (E : (2 ^ 64)%N = N.of_nat (2 ^ 64)) by (rewrite Nat2N.inj_pow; reflexivity).
  rewrite E in H. lia.
Qed.
Lemma wdig s n : (N.of_nat n < 2 ^ N.of_nat (8 * hash_bytes s))%N -> bounded_digest s n.
Proof.
  intro H. unfold bounded_digest, bounded_width.
  assert (E : (2 ^ N.of_nat (8 * hash_bytes s))%N = N.of_nat (2 ^ (8 * hash_bytes s)))
    by (rewrite Nat2N.inj_pow; reflexivity).
  rewrite E in H. lia.
Qed.
Ltac fits := lazymatch goal with
  | |- bounded _ => apply w64; vm_compute; reflexivity
  | |- bounded_digest _ _ => apply wdig; vm_compute; reflexivity
  | |- valid _ => apply validb_spec; vm_compute; reflexivity
  | |- _ /\ _ => split; fits
  | |- True => exact I
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor; fits
  | |- _ => progress cbn -[bounded bounded_digest valid utf8len]; fits
  end.
(* The length of the object in the last byte of ℓ bytes. *)
Definition pad (ell : nat) (b : Bytes) : Bytes :=
  match ell with 0 => [] | S k => repeat (byte 0) k ++ [byte (length b)] end.
Lemma pad_ok s : HashOk s (pad (hash_bytes s)).
Proof.
  intro b. unfold pad. destruct (hash_bytes s) as [|k]; [reflexivity|].
  rewrite length_app, repeat_length. cbn. lia.
Qed.
Definition run_p (s : Scheme) : GateParams :=
  codec_gate s 1 3 gbw0 (pad (hash_bytes s)) (fun _ => true) (dec (pList pSeg)).
Lemma run_params s : EncParams (run_p s).
Proof.
  apply codec_encparams; [apply pad_ok|]. intros b gs E.
  exact (proj1 (dec_c2 _ _ (proj2 (laws_list True _ _ (laws_seg True))) b gs E)).
Qed.
(* ℓ = 0: every digest is 0. One Entry, one record, a quote and its translation. *)
Definition s0 : Scheme := mkScheme 0.
Definition e0 : Entry :=
  mkEntry (mkId 0) (mkId 0) (Some 1) (mkId 0) 0 [1576] [] [] [] (mkId 0).
Definition a0 : Anchor :=
  mkAnchor (mkId 0) (mkId 0) 0 1 (mkId 0) (mkId 7) [49] verified (mkBasis 0 None (mkId 0)).
Definition pi0 : Policy := mkPolicy (mkId 0) 0 100
  [rho 1 citation; rho 2 translation; rho 3 external_model; rho 4 derived_display]
  [] [] [] [] [].
Definition r0 : PepRecord :=
  mkPepRecord (mkId 0) external_model (mkId 5) (mkId 0) (mkId 6) (mkId 7) 0 1 (mkId 2)
    None (mkId 3) (mkId 4) (mkId 0) (enc (fList fSeg) gs0) 1 (mkId 0).
Definition env0 : Env := mkEnv (mkManifest 1 [e0] [a0]) pi0 [pi0] [r0] c_w 1.
Definition sk0 : Sk := mkSk (mkId 1)
  [SQ (mkId 1) (mkId 0) 0 1 (Some (mkPageRequest (mkId 0) false)); ST (mkId 2) (mkId 1);
   SX (mkId 3) 2 (map byte [255])].
Definition unit0 : RawUnit :=
  mkRawUnit (enc (fSk s0) sk0) [(mkId 2, enc (fTP s0) (mkTP (mkId 0) (mkId 2)))].
Definition out0 : Unit := UnitOk (mkHeader (mkId 1) (mkId 0) (mkId 0) c_w 1)
  [mkItem (mkId 1) KQ (DQ (mkQuote (mkId 1) [1576] (mkId 0) 0 1 (mkId 0) (mkId 0) (mkId 0) 0
     (mkId 0) (mkId 0) (Verified (mkId 0) [mkId 7] [mkId 0]) 100));
   mkItem (mkId 2) (KT (mkId 1)) (DT (mkTrans (mkId 2) (mkId 1) (mkId 0) 0 1 (mkId 2) gs0
     Unreviewed (mkId 0) (mkId 3) (mkId 4) None 100));
   mkItem (mkId 3) (KX 2) (DW unsupported_type)].
Example run_0 : gate_a (run_p s0) env0 unit0 = out0 /\ Premises (run_p s0) env0 unit0 /\
  Enc (fUnit s0) out0 /\ dec (prs s0 RUnit) (enc (fUnit s0) out0) = Some out0 /\
  dec (prs s0 RSk) (sb unit0) = Some sk0.
Proof.
  split; [vm_compute; reflexivity|]. split.
  { split; [apply run_params|]. split; [fits|]. split; [fits|]. split; [fits|].
    split; [fits|]. split; [fits|]. split; fits. }
  split; [unfold out0, gs0; fits|]. split; vm_compute; reflexivity.
Qed.
(* ℓ = 32, the working length: the witness of W7(ii). The length of the output is
   counted by hand: the number, the header, the count, the item Q, the item T. *)
Definition s32 : Scheme := mkScheme 32.
Definition env32 : Env := mkEnv M2 Pi_w [Pi_w] [r_w (enc (fList fSeg) gs0)] c_w 1.
Definition unit32 : RawUnit := mkRawUnit (enc (fSk s32) sk2) [(mkId 2, enc (fTP s32) tp0)].
Example run_32 : exists h q x,
  gate_a (run_p s32) env32 unit32 =
    UnitOk h [mkItem (mkId 1) KQ (DQ q); mkItem (mkId 2) (KT (mkId 1)) (DT x)] /\
  q_page q = Verified (mkId 40) [mkId 0] [mkId 1] /\
  Premises (run_p s32) env32 unit32 /\ Enc (fUnit s32) (gate_a (run_p s32) env32 unit32) /\
  length (enc (fUnit s32) (gate_a (run_p s32) env32 unit32)) = 1 + 113 + 8 + 341 + 181.
Proof.
  do 3 eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  assert (P : Premises (run_p s32) env32 unit32).
  { split; [apply run_params|]. split; [fits|]. split; [fits|]. split; [fits|].
    split; [fits|]. split; [fits|]. split; fits. }
  split; [exact P|]. split; [exact (proj1 (premises_enc _ _ _ _) (ENC_holds _ _ _) P)|].
  vm_compute. reflexivity.
Qed.

(* ---------- NV-DEC for the decoders of the codec, every ℓ ≥ 1 ---------- *)
Theorem codec_nv : forall s n nmax Hash b0, 1 <= hash_bytes s -> FrameFits s -> 2 <= nmax ->
  let p parseT := codec_gate s n nmax gbw0 Hash (fun _ => true) parseT in
  forall parseT, parseT b0 = Some gs0 -> NV_DEC (p parseT) /\ NV_a_i_at (p parseT) /\
    NV_a_ii_at (p parseT) /\ NV_a_iii_at (p parseT) /\ NV_a_iv_at (p parseT).
Proof.
  intros s n nmax Hash b0 L F N p parseT R.
  assert (B : forall k, k < 256 -> bounded_digest s k).
  { intros k K. unfold bounded_digest, bounded_width. rewrite <- pow256.
    apply (Nat.lt_le_trans _ _ _ K). rewrite <- (Nat.pow_1_r 256) at 1.
    apply Nat.pow_le_mono_r; [discriminate|exact L]. }
  assert (G : NV_GB (p parseT)) by exact P0_NV_GB.
  assert (FR : NV_FR (p parseT)) by exact P0_NV_FR.
  assert (SK : forall x, In x [sk1; sk2; sk3; sk4] -> Enc (fSk s) x).
  { intros x J. apply area_sk.
    repeat (destruct J as [<-|J]; [|]); [..|destruct J];
      (split; [split; [fits|split; [fits|]]|repeat constructor]);
      repeat (apply Forall_cons || apply Forall_nil);
      (split; [fits|cbn -[bounded bounded_digest]];
       repeat match goal with |- _ /\ _ => split end;
       first [fits|apply B; apply Nat.ltb_lt; reflexivity]). }
  assert (Dd : NV_DEC (p parseT)).
  { split; [|split].
    - intros x J. exists (enc (fSk s) x). exact (C1_holds s RSk F x (SK x J)).
    - exists (enc (fTP s) tp0). apply (C1_holds s RTP I). split; [|fits].
      apply (B 9). apply Nat.ltb_lt. reflexivity.
    - now exists b0. }
  split; [exact Dd|]. split; [exact (NV_a_i_holds (p parseT) L G Dd N)|].
  split; [exact (NV_a_ii_holds (p parseT) L G Dd N)|].
  split; [exact (NV_a_iii_holds (p parseT) L G Dd N FR)|exact (NV_a_iv_holds (p parseT) L G Dd N)].
Qed.

(* ---------- Every unknown number of a constructor ---------- *)
Definition count (t : Ty) : option nat := match t with
  | RBool | REffect | RUnit => Some 2 | RAnchorStatus | RPageSt | RKind | RDecision => Some 3
  | ROp => Some 16 | RTSt => Some 1 | RReason => Some 26 | _ => None end.
Theorem unknown_numbers : forall s t k, count t = Some k ->
  forall x r, k <= byte_nat x -> prs s t (x :: r) = None.
Proof.
  intros s t k C x r L.
  assert (A : forall T (alts : list (parser T)), length alts <= byte_nat x ->
    pAlt alts (x :: r) = None).
  { intros T alts H. cbn [pAlt]. now rewrite (proj2 (nth_error_None alts _) H). }
  destruct t; try discriminate C; injection C as <-; apply A; exact L.
Qed.

Set Printing Width 100.
Print Assumptions be_digits.
Print Assumptions unit_same.
Print Assumptions unit_area.
Print Assumptions ENC_direct.
Print Assumptions C4_two.
Print Assumptions C4_same_label.
Print Assumptions from_bytes.
Print Assumptions run_0.
Print Assumptions run_32.
Print Assumptions codec_nv.
Print Assumptions unknown_numbers.

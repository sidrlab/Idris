(* W11. The bounds of ENC for the quotes are exact: which sizes, offsets, times,
   pages and anchors are released under the premises of §15. The upper bounds of
   TheoremsEncQ need no premise, the values up to them are given by one family of
   inputs. *)
From Stdlib Require Import List Arith Bool FinFun Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg TextRefl GenericSpec
  GenericRefl ManifestSpec PolicySpec PageSpec InputSpec AdmissibleA GateA GateAComplete
  NonVacuityA CodecSpec CodecRefl CodecTypesRefl TheoremsCodec TheoremsOrder TheoremsArea
  TheoremsEnc TheoremsEncQ.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- A quote with given sizes ---------- *)
(* A quote with the property R is released for the scheme s, already under the
   premises of §15. *)
Definition Occurs (s : Scheme) (R : Env -> QuoteOut -> Prop) : Prop :=
  exists p e u q, gp_scheme p = s /\ Premises p e u /\ HasQuote (gate_a p e u) q /\ R e q.
Lemma occurs_weaken s (R R' : Env -> QuoteOut -> Prop) :
  (forall e q, R e q -> R' e q) -> Occurs s R -> Occurs s R'.
Proof.
  intros H (p & e & u & q & S & A & Q & K). exists p, e, u, q.
  exact (conj S (conj A (conj Q (H e q K)))).
Qed.
(* One item SQ over one entry e. The text x of the quote stands in txt(e) after
   off scalars U+0062, and e begins at a − off, so x begins at a. The ends of x
   are in att and the oracle answers None. The policy and its only rule are in
   force on [t, v). *)
Section Witness.
Variables (s : Scheme) (off a : nat) (x : Text) (t v : Time) (ans : list Anchor)
  (pr : option PageRequest) (pg : PageSt).
Definition w_entry : Entry :=
  mkEntry (mkId 0) (mkId 0) None (mkId 0) (a - off) (repeat 98 off ++ x) [] []
    [a; a + length x] (mkId 0).
Definition w_man : Manifest := mkManifest 0 [w_entry] ans.
Definition w_rule : Rule :=
  mkRule (mkId 0) AllowRule Any Any Any Any citation Any (mkId 0) t v.
Definition w_policy : Policy := mkPolicy (mkId 0) t (v - t) [w_rule] [] [] [] [] [].
Definition w_ctx : RequestContext := mkContext (mkId 0) (mkId 0) (mkId 0) (mkId 0) None.
Definition w_item : SItem := SQ (mkId 0) (mkId 0) off (length x) pr.
Definition w_params : GateParams :=
  mkGateParams s 1 (fun _ _ _ _ => None) (fun _ => Some (mkSk (mkId 0) [w_item]))
    (fun _ => None) (fun _ => None) (fun _ => mkId 0).
Definition w_env : Env := mkEnv w_man w_policy [] [] w_ctx t.
Definition w_quote : QuoteOut :=
  mkQuote (mkId 0) x (mkId 0) off (length x) (mkId 0) (mkId 0) (mkId 0) a (mkId 0)
    (mkId 0) pg v.

Hypothesis X : 1 <= length x /\ valid x.
Hypothesis P : off <= a /\ bounded (a + length x) /\ bounded (off + utf8len x).
Hypothesis T : t < v /\ bounded v.
Hypothesis ANS : Enc (fSet (by_enc (fAnchor s)) (fAnchor s)) ans /\
  NoDup (map aid ans) /\
  forall b, In b ans -> arev b = mkId 0 /\ 1 <= alen b /\ bounded (aoff b + alen b).
Hypothesis PR : forall r, pr = Some r -> Enc (did s) (requested_fac r).
Hypothesis PG : PageOK w_man w_policy t pr (mkId 0) a (length x) pg.

Lemma plain n : valid (repeat 98 n) /\ utf8len (repeat 98 n) = n.
Proof.
  split; [|induction n; [reflexivity|cbn; now rewrite IHn]].
  apply Forall_forall. intros c I. apply repeat_spec in I as ->.
  apply scalarb_spec. reflexivity.
Qed.
Lemma w_length : length (txt w_entry) = off + length x.
Proof. cbn [txt w_entry]. now rewrite length_app, repeat_length. Qed.
Lemma w_man_enc : Enc (fManifest s) w_man.
Proof.
  destruct X as (_ & V), P as (O & B & Bt), ANS as (E & _). pose proof zero_fits as Z.
  split; [exact (Z 64)|]. split; [|exact E].
  split; [|exact I]. split; [apply small_u64; cbn; lia|]. constructor; [|constructor].
  assert (Bo : bounded (a - off)) by (refine (le_u64 _ _ _ B); lia).
  assert (Ba : bounded a) by (refine (le_u64 _ _ _ B); lia).
  assert (Tx : Enc fText (repeat 98 off ++ x)).
  { destruct (plain off) as [Vp Lp]. split; [now apply Forall_app|].
    rewrite utf8len_app, Lp. exact Bt. }
  assert (T0 : Enc fText []) by (split; [constructor|exact (Z 64)]).
  assert (At : Enc (fList u64) [a; a + length x]).
  { split; [apply small_u64; cbn; lia|]. constructor; [exact Ba|now repeat constructor]. }
  exact (conj (Z _) (conj (Z _) (conj Logic.I (conj (Z _) (conj Bo (conj Tx (conj T0
    (conj T0 (conj At (Z _)))))))))).
Qed.
Lemma w_policy_enc : Enc (fPolicy s) w_policy /\ bounded (t + (v - t)).
Proof.
  destruct T as [L B]. pose proof zero_fits as Z.
  assert (Bt : bounded t) by (refine (le_u64 _ _ _ B); lia).
  assert (E0 : forall A (F : Format A), Enc (fList F) [])
    by (intros A F; split; [exact (Z 64)|constructor]).
  assert (R : Enc (fList (fRule s)) [w_rule]).
  { split; [apply small_u64; cbn; lia|]. constructor; [|constructor].
    exact (conj (Z 64) (conj Logic.I (conj Logic.I (conj Logic.I (conj Logic.I
      (conj Logic.I (conj Logic.I (conj Logic.I (conj (Z 64) (conj Bt B)))))))))). }
  split; [|now replace (t + (v - t)) with v by lia].
  assert (Bv : bounded (v - t)) by (refine (le_u64 _ _ _ B); lia).
  exact (conj (Z _) (conj Bt (conj Bv (conj R (conj (E0 _ _) (conj (E0 _ _) (conj (E0 _ _)
    (conj (E0 _ _) (E0 _ _))))))))).
Qed.
Lemma w_sk_enc : Enc (fSk s) (mkSk (mkId 0) [w_item]).
Proof.
  destruct P as (O & B & Bt). pose proof zero_fits as Z.
  split; [exact (Z 64)|]. split; [apply small_u64; cbn; lia|]. constructor; [|constructor].
  split; [exact (Z 64)|]. split; [exact (Z _)|].
  split; [refine (le_u64 _ _ _ Bt); cbn; lia|]. split; [refine (le_u64 _ _ _ B); cbn; lia|].
  cbn. destruct pr as [r|]; [|exact I]. split; [exact (PR r eq_refl)|].
  now destruct (fallback r).
Qed.
Lemma w_admitted : AdmUnit w_params w_man w_policy w_ctx t (mkSk (mkId 0) [w_item]).
Proof.
  destruct X as (Lx & V), P as (O & B & Bt), T as (Tv & Bv), ANS as (_ & N & A).
  pose proof w_length as LT. cbn [txt w_entry] in LT.
  pose proof (proj1 (area_manifest s w_man) w_man_enc) as (K8' & (TX & _) & _).
  pose proof w_policy_enc as (PE & BE).
  split; [|split; [|split; [|split]]].
  - split; [split; [repeat constructor; intros []|exact N]|].
    split; [intros e I; rewrite Forall_forall in TX; exact (TX e I)|].
    split.
    { intros e [<-|[]]. split; [apply Nat.le_0_l|]. split; [|discriminate].
      unfold hi. cbn [base txt cr w_entry length]. rewrite LT.
      refine (le_u64 _ _ _ B). lia. }
    split.
    { intros e f [<-|[]] [<-|[]] _. split; [reflexivity|]. split; [discriminate|].
      intros. congruence. }
    split.
    { intros b I. destruct (A b I) as (R & L & Bb). split; [exact L|]. split; [exact Bb|].
      split; [exists w_entry; split; [now left|now rewrite R]|].
      intros e n [<-|[]] _ E. discriminate E. }
    split; [exact I|]. split; [|exact K8'].
    split; [|split; [discriminate|discriminate]].
    intros e y [<-|[]] I. cbn [base txt w_entry]. rewrite LT.
    destruct I as [<-|[<-|[]]]; lia.
  - split; [repeat constructor; intros []|]. split; [cbn; lia|].
    split; [intros r [<-|[]]; exact Tv|]. split; [now apply area_policy|exact BE].
  - split; cbn; lia.
  - pose proof (zero_fits 64) as Z. now repeat (split; [exact Z|]).
  - pose proof (proj1 (area_sk s _) w_sk_enc) as (S & _).
    split; [repeat constructor; intros []|]. split; [apply le_n|]. split; [exact S|].
    intros [|[|i]] y qr E; discriminate E.
Qed.
Lemma w_quoted : AdmQ w_params w_man w_policy w_ctx t w_item w_quote.
Proof.
  destruct X as (Lx & _), P as (O & _), T as (Tv & _). pose proof w_length as LT.
  assert (NR : forall A (y : A) z, ~ revoked_at [] y z) by (intros A y z (b & [] & _)).
  exists w_entry.
  split.
  { split; [now left|]. split; [reflexivity|]. split; [|apply NR].
    now intros e' [<-|[]] _. }
  split; [split; [exact Lx|rewrite LT; apply le_n]|].
  split.
  { exists (repeat 98 off), []. rewrite app_nil_r. split; [reflexivity|].
    split; [apply repeat_length|reflexivity]. }
  split.
  { split; right; (split; [reflexivity|]); cbn [base att w_entry].
    - left. lia.
    - right. left. lia. }
  split; [now left|]. split.
  { split; [apply NR|]. split.
    - exists w_rule. split; [now left|]. split; [reflexivity|].
      split; [repeat (split; [exact I|]); now repeat split|]. split; [|apply NR].
      split; [apply le_n|exact Tv].
    - intros (r & [<-|[]] & E & _). discriminate E. }
  split; [repeat (split; [reflexivity|]); cbn [q_aoff w_quote base w_entry]; split;
    [lia|now split]|].
  split; [exact PG|]. exists v. split.
  - split; [cbn; lia|]. split; [|left; cbn; lia].
    intros b [(r & [<-|[]] & _ & [->| ->])|[(k & [] & _)|[]]] L; cbn in *; lia.
  - split; [apply le_n|]. split; [|now left]. intros b [[]|(k & [] & _)].
Qed.
(* All premises of §15 hold, the output has the quote. *)
Theorem witness : Premises w_params w_env (mkRawUnit [] []) /\
  HasQuote (gate_a w_params w_env (mkRawUnit [] [])) w_quote.
Proof.
  pose proof (zero_fits 64) as Z. destruct T as (Tv & Bv). split.
  - split.
    + split; [intro m; exact (zero_fits _)|]. split; [|split; discriminate].
      intros b sk E. injection E as <-. exact w_sk_enc.
    + split; [exact w_man_enc|]. split; [exact (proj1 w_policy_enc)|].
      split; [split; [exact Z|constructor]|]. split; [split; [exact Z|constructor]|].
      split; [now repeat (split; [exact Z|])|].
      split; [refine (le_u64 _ _ _ Bv); cbn; lia|].
      split; [exact Z|split; [exact Z|constructor]].
  - destruct (T4c_unit w_params w_env (mkRawUnit [] []) _ eq_refl w_admitted)
      as (h & l & OUT & _).
    destruct (T4c_Q w_params w_env (mkRawUnit [] []) _ h l 0 _ _ _ _ _ eq_refl w_admitted
      OUT eq_refl) as (it & N & D).
    exists h, l. split; [exact OUT|]. exists it.
    split; [exact (nth_error_In _ _ N)|exact (D _ w_quoted)].
Qed.
End Witness.

(* ---------- The bounds are exact ---------- *)
Lemma scalar_of_width k : 1 <= k <= 4 -> exists c, scalar c /\ u8 c = k.
Proof.
  intro K. assert (C : k = 1 \/ k = 2 \/ k = 3 \/ k = 4) by lia.
  destruct C as [->|[->|[->| ->]]]; [exists 98|exists 1576|exists 2048|exists 65536];
    (split; [apply scalarb_spec|]; vm_compute; reflexivity).
Qed.
Lemma text_of_size : forall len n, len <= n <= 4 * len ->
  exists x, valid x /\ length x = len /\ utf8len x = n.
Proof.
  induction len as [|len IH]; intros n N.
  - exists []. split; [constructor|]. split; [reflexivity|cbn; lia].
  - destruct (scalar_of_width (Nat.min 4 (n - len)) ltac:(lia)) as (c & S & W).
    destruct (IH (n - Nat.min 4 (n - len)) ltac:(lia)) as (x & V & L & U).
    exists (c :: x). split; [now constructor|]. cbn [length utf8len]. lia.
Qed.
(* The sizes, the offsets and the times. A scalar has one to four bytes, off + n is
   bounded by utf8len(txt(e)) and a + len by hi(e). *)
Theorem quote_exact : forall s off len a n t v,
  Occurs s (fun e q => env_t e = t /\ q_off q = off /\ q_len q = len /\ q_aoff q = a /\
    utf8len (q_txt q) = n /\ q_vu q = v) <->
  1 <= len /\ len <= n <= 4 * len /\ bounded (off + n) /\
  off <= a /\ bounded (a + len) /\ t < v /\ bounded v.
Proof.
  intros s off len a n t v. split.
  - intros (p & e & u & q & <- & _ & Q & <- & <- & <- & <- & <- & <-).
    destruct (quote_text p e u q Q) as (_ & L & L1 & BT).
    destruct (quote_span p e u q Q) as (O & BS).
    destruct (quote_time p e u q Q) as (T & V & B).
    split; [exact L1|].
    split; [rewrite <- L; split; [apply length_utf8len|apply utf8len_max]|].
    split; [exact BT|]. split; [exact O|]. split; [exact BS|]. split; [exact T|].
    exact (le_u64 _ _ V B).
  - intros (L & N & BT & O & BS & T & BV).
    destruct (text_of_size len n N) as (x & V & <- & <-).
    destruct (witness s off a x t v [] None NoClaim) as [PR Q].
    + now split.
    + now split.
    + now split.
    + split; [split; [split; [exact (zero_fits 64)|constructor]|exact I]|].
      split; [constructor|intros b []].
    + discriminate.
    + reflexivity.
    + exists (w_params s off x None), (w_env off a x t v []), (mkRawUnit [] []),
        (w_quote off a x v NoClaim). now repeat (split; [assumption || reflexivity|]).
Qed.

(* k pages and n anchors: the scalar j of the quote is on the page j, the anchor i
   covers the scalar min(i, k − 1). *)
Definition page_anchor (k i : nat) : Anchor :=
  mkAnchor (mkId i) (mkId 0) (Nat.min i (k - 1)) 1 (mkId 0) (mkId (Nat.min i (k - 1))) []
    verified (mkBasis 0 None (mkId 0)).
Definition page_anchors (k n : nat) : list Anchor := map (page_anchor k) (seq 0 n).
Lemma page_anchors_in k n b : In b (page_anchors k n) <->
  exists i, i < n /\ b = page_anchor k i.
Proof.
  unfold page_anchors. rewrite in_map_iff. split; intros (i & H).
  - destruct H as [<- I]. apply in_seq in I. exists i. split; [lia|reflexivity].
  - destruct H as [L ->]. exists i. split; [reflexivity|apply in_seq; lia].
Qed.
Lemma sorted_seq {A} (R : A -> A -> Prop) f n : (forall i, S i < n -> R (f i) (f (S i))) ->
  StrictlySorted R (map f (seq 0 n)).
Proof.
  intro H. apply StrictlySorted_index. intros i x y X Y.
  rewrite nth_error_map in X, Y.
  assert (N : S i < length (seq 0 n)).
  { apply nth_error_Some. intro E. rewrite E in Y. discriminate Y. }
  rewrite length_seq in N. rewrite nth_error_seq in X, Y.
  replace (i <? n) with true in X by (symmetry; apply Nat.ltb_lt; lia).
  replace (S i <? n) with true in Y by (symmetry; apply Nat.ltb_lt; lia).
  injection X as <-. injection Y as <-. exact (H i N).
Qed.
Lemma compress_all {A} (f : A -> A -> bool) l :
  StrictlySorted (fun x y => f x y = false) l -> compress f l = l.
Proof.
  induction l as [|x [|y l] IH]; intro H; [reflexivity|reflexivity|].
  destruct H as [E H]. now rewrite compress_two, E, (IH H).
Qed.
Lemma ids_nodup tag n : NoDup (map (@mkId tag) (seq 0 n)).
Proof. apply Injective_map_NoDup; [intros x y E; now injection E|apply seq_NoDup]. Qed.
(* The set M.A: in the order of the encodings, which begin with aid. *)
Lemma page_anchors_enc s k n : bounded n -> n <= 2 ^ (8 * hash_bytes s) ->
  Enc (fSet (by_enc (fAnchor s)) (fAnchor s)) (page_anchors k n) /\
  NoDup (map aid (page_anchors k n)) /\
  forall b, In b (page_anchors k n) -> arev b = mkId 0 /\ 1 <= alen b /\ bounded (aoff b + alen b).
Proof.
  intros B D. pose proof zero_fits as Z. split; [split; [split|]|split].
  - unfold page_anchors. now rewrite length_map, length_seq.
  - apply Forall_forall. intros b I. apply page_anchors_in in I as (i & L & ->).
    assert (Bi : bounded (Nat.min i (k - 1))) by (refine (le_u64 _ _ _ B); lia).
    assert (T0 : Enc fText []) by (split; [constructor|exact (Z 64)]).
    exact (conj (Nat.lt_le_trans _ _ _ L D) (conj (Z _) (conj Bi (conj (small_u64 1 ltac:(lia))
      (conj (Z _) (conj Bi (conj T0 (conj Logic.I (conj (Z 64) (conj Logic.I (Z _))))))))))).
  - apply sorted_seq. intros i L. set (rest := fun i => enc (kinds (anchor_rest s))
      (tuple (anchor_rest s) (page_anchor k i))).
    change (LexLt (be (hash_bytes s) i ++ rest i) (be (hash_bytes s) (S i) ++ rest (S i))).
    apply LexLt_app; [now rewrite !be_length|]. left. rewrite <- pow256 in D.
    apply be_order; lia.
  - unfold page_anchors. rewrite map_map. exact (ids_nodup AnchorTag n).
  - intros b I. apply page_anchors_in in I as (i & L & ->). split; [reflexivity|].
    split; [apply le_n|]. refine (le_u64 _ _ _ B). cbn [aoff alen page_anchor]. lia.
Qed.
Lemma page_live m pi t k n b : anchors m = page_anchors k n -> rva pi = [] ->
  Live m pi t (mkId 0) (mkId 0) b <-> exists i, i < n /\ b = page_anchor k i.
Proof.
  intros A R. unfold Live. rewrite A, page_anchors_in. split; [now intros [I _]|].
  intros (i & L & ->). split; [now exists i|]. split; [reflexivity|].
  split; [|now split]. unfold RevA. rewrite R. now intros (b & [] & _).
Qed.
Lemma pages_ok m pi t k n : anchors m = page_anchors k n -> rva pi = [] -> 1 <= k <= n ->
  PageOK m pi t (Some (mkPageRequest (mkId 0) false)) (mkId 0) 0 k
    (Verified (mkId 0) (map mkId (seq 0 k)) (map mkId (seq 0 n))).
Proof.
  intros A R K. pose proof (fun b => page_live m pi t k n b A R) as V.
  assert (At : forall j, j < k -> PageAt m pi t (mkId 0) (mkId 0) j (mkId j)).
  { intros j J. exists (page_anchor k j). split; [apply V; exists j; split; [lia|reflexivity]|].
    unfold InSpan. cbn [aoff alen page page_anchor]. replace (Nat.min j (k - 1)) with j by lia.
    split; [lia|reflexivity]. }
  assert (Un : forall j g, j < k -> PageAt m pi t (mkId 0) (mkId 0) j g -> g = mkId j).
  { intros j g J (b & L & I & <-). apply V in L as (i & _ & ->).
    unfold InSpan in I. cbn [aoff alen page page_anchor] in *. f_equal. lia. }
  left. exists (map mkId (seq 0 k)), (map mkId (seq 0 n)).
  split; [reflexivity|]. split; [split|split].
  - intros j J. exists (mkId j). apply At. unfold InSpan in J. lia.
  - intros j g g' J G G'. unfold InSpan in J.
    rewrite (Un j g ltac:(lia) G), (Un j g' ltac:(lia) G'). reflexivity.
  - exists (map mkId (seq 0 k)). split; [now rewrite length_map, length_seq|]. split.
    + intros j g E. rewrite nth_error_map, nth_error_seq in E.
      destruct (j <? k) eqn:J; [|discriminate E]. injection E as <-.
      apply Nat.ltb_lt in J. exact (At j J).
    + symmetry. apply compress_all, sorted_seq. intros i _. cbn [id_nat].
      apply Nat.eqb_neq. lia.
  - split; [apply sorted_seq; intros i _; apply Nat.lt_succ_diag_r|].
    intro y. rewrite in_map_iff. split.
    + intros (i & <- & I). apply in_seq in I. exists (page_anchor k i).
      split; [apply V; exists i; split; [lia|reflexivity]|]. split; [reflexivity|].
      exists (Nat.min i (k - 1)). unfold InSpan. cbn [aoff alen page_anchor]. lia.
    + intros (b & L & <- & _). apply V in L as (i & L & ->).
      exists i. split; [reflexivity|apply in_seq; lia].
Qed.
(* The counts of the pages and of the anchors. Each page needs an anchor of its
   own and each anchor needs a digest. *)
Theorem pages_exact : forall s k n,
  Occurs s (fun _ q => exists f ps ids, q_page q = Verified f ps ids /\
    length ps = k /\ length ids = n) <->
  1 <= k <= n /\ bounded n /\ n <= 2 ^ (8 * hash_bytes s).
Proof.
  intros s k n. split.
  - intros (p & e & u & q & <- & _ & Q & f & ps & ids & E & <- & <-).
    destruct (quote_page p e u q Q) as (PG & H).
    destruct (H f ps ids E) as (H1 & _ & H2 & _ & H3).
    split; [now split|]. split; [|exact H3].
    rewrite E in PG. exact (proj1 (proj1 (proj2 (proj2 PG)))).
  - intros (K & B & D). destruct (plain k) as [V U].
    destruct (page_anchors_enc s k n B D) as (A1 & A2 & A3).
    set (pr := Some (mkPageRequest (mkId 0) false)).
    set (pg := Verified (mkId 0) (map mkId (seq 0 k)) (map mkId (seq 0 n))).
    assert (Bk : bounded k) by (refine (le_u64 _ _ _ B); lia).
    assert (W : Premises (w_params s 0 (repeat 98 k) pr)
        (w_env 0 0 (repeat 98 k) 0 1 (page_anchors k n)) (mkRawUnit [] []) /\
      HasQuote (gate_a (w_params s 0 (repeat 98 k) pr)
        (w_env 0 0 (repeat 98 k) 0 1 (page_anchors k n)) (mkRawUnit [] []))
        (w_quote 0 0 (repeat 98 k) 1 pg)).
    { apply witness.
      - rewrite repeat_length. split; [apply K|exact V].
      - rewrite repeat_length, U. split; [apply le_n|]. now split.
      - split; [apply le_n|apply small_u64; lia].
      - now split.
      - intros r E. injection E as <-. exact (zero_fits _).
      - rewrite repeat_length. now apply pages_ok. }
    destruct W as [PR Q].
    exists (w_params s 0 (repeat 98 k) pr), (w_env 0 0 (repeat 98 k) 0 1 (page_anchors k n)),
      (mkRawUnit [] []), (w_quote 0 0 (repeat 98 k) 1 pg).
    split; [reflexivity|]. split; [exact PR|]. split; [exact Q|].
    exists (mkId 0), (map mkId (seq 0 k)), (map mkId (seq 0 n)). split; [reflexivity|].
    now rewrite !length_map, !length_seq.
Qed.

(* ---------- The greatest values ---------- *)
(* A quote with the text of 2^64 − 1 bytes, a quote at the end of a long entry, a
   quote from a short fragment with a great base, a lease until 2^64 − 1. *)
Corollary quote_extremes : forall s,
  Occurs s (fun _ q => q_len q + 1 = 2 ^ 64 /\ utf8len (q_txt q) + 1 = 2 ^ 64) /\
  Occurs s (fun _ q => q_off q + 2 = 2 ^ 64 /\ q_aoff q + 2 = 2 ^ 64) /\
  Occurs s (fun _ q => q_off q = 0 /\ q_aoff q + 2 = 2 ^ 64) /\
  Occurs s (fun e q => env_t e = 0 /\ q_vu q + 1 = 2 ^ 64).
Proof.
  intro s. pose proof (quote_exact s) as H. unfold bounded, bounded_width in H.
  assert (N : 32 < 2 ^ 64) by (apply small_u64; lia).
  revert H N. generalize (2 ^ 64). intros N H L.
  assert (K : forall off len a n v, 1 <= len -> len <= n <= 4 * len -> off + n < N ->
    off <= a -> a + len < N -> 0 < v -> v < N -> Occurs s (fun e q => env_t e = 0 /\
      q_off q = off /\ q_len q = len /\ q_aoff q = a /\ utf8len (q_txt q) = n /\ q_vu q = v))
    by (intros; now apply H).
  split; [|split; [|split]].
  - refine (occurs_weaken s _ _ _ (K 0 (N - 1) 0 (N - 1) 1 _ _ _ _ _ _ _)); lia.
  - refine (occurs_weaken s _ _ _ (K (N - 2) 1 (N - 2) 1 1 _ _ _ _ _ _ _)); lia.
  - refine (occurs_weaken s _ _ _ (K 0 1 (N - 2) 1 1 _ _ _ _ _ _ _)); lia.
  - refine (occurs_weaken s _ _ _ (K 0 1 0 1 (N - 1) _ _ _ _ _ _ _)); lia.
Qed.
(* For ℓ ≥ 8 both counts reach 2^64 − 1, for a smaller ℓ the count of the digests. *)
Corollary pages_extreme : forall s,
  let top := Nat.min (2 ^ 64 - 1) (2 ^ (8 * hash_bytes s)) in
  Occurs s (fun _ q => exists f ps ids, q_page q = Verified f ps ids /\
    length ps = top /\ length ids = top).
Proof.
  intros s top. apply pages_exact.
  assert (N : 32 < 2 ^ 64) by (apply small_u64; lia).
  assert (D : 2 ^ (8 * hash_bytes s) <> 0) by (apply Nat.pow_nonzero; discriminate).
  unfold top, bounded, bounded_width. revert N D.
  generalize (2 ^ 64) (2 ^ (8 * hash_bytes s)). lia.
Qed.

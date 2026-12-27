(* W9. The bytes of E0b: the laws for the types of CodecSpecB, C4 and the reader of obj for the 20
   labels, addresses, the order of V, the bytes of the values of E0a, and ENC_b. Statements follow
   the section on coding of research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63). *)
From Stdlib Require Import String List Arith.
From Idris Require Import Types W2Types TextSpec GenericSpec CodecSpec CodecAlg CodecRefl
  CodecTypesRefl TheoremsCodec TheoremsObj TheoremsEncT TheoremsOrder GenericRefl ReviewSpec
  AdmissibleB CodecSpecB CodecTypesAlgB CodecTypesReflB ReviewAlg ReviewRefl GateB
  StatementsB.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- C1–C3 ---------- *)
(* For every type of the list and under every label the reader gives back the value, also with other
   bytes after it, reads nothing else, and the encoding of one value never starts another one. *)
Theorem C123_b s : let d t := dec (prsB s t) in
  C1_codecB s d /\ C1r_codecB s (prsB s) /\ C2_codecB s d /\ C3_codecB s.
Proof.
  split; [|split; [|split]]; intro t; destruct (laws_all_b True s t) as [H1 H2].
  - exact (dec_c1 _ _ (H1 I)).
  - exact (H1 I).
  - exact (dec_c2 _ _ H2).
  - exact (laws_c3 _ _ (conj H1 H2)).
Qed.

(* ---------- The order of V ---------- *)
(* C5: on encodable pairs PairLt is the order of the bytes. *)
Theorem pairs_by_bytes s : C5 (did s ** did s)%format PairOrder.
Proof. exact (proj2 (C5_holds s) (ODid ProtoTag) (ODid ReportTag)). Qed.
Corollary V_by_bytes s V : Forall (Enc (did s ** did s)%format) V ->
  (StrictlySorted PairLt V <-> StrictlySorted (by_enc (did s ** did s)%format) V).
Proof.
  induction V as [|x [|y V] IH]; intro F; [now split|now split|].
  inversion F as [|? ? X F']; subst. inversion F' as [|? ? Y _]; subst.
  pose proof (pairs_by_bytes s x y X Y) as E. specialize (IH F').
  change ((PairLt x y /\ StrictlySorted PairLt (y :: V)) <->
    (by_enc (did s ** did s)%format x y /\
     StrictlySorted (by_enc (did s ** did s)%format) (y :: V))).
  unfold by_enc at 1. rewrite IH. change (PairLt x y) with (order_lt PairOrder x y). now rewrite E.
Qed.

(* ---------- Labels, C4 ---------- *)
Definition new_labels : list LabelB := [LClaim; LReport; LEvent; LNote; LKey; LRegistry].
Definition all_labels_b : list LabelB := map Old all_labels ++ new_labels.
(* The 20 labels and the five that stay without a type are different, and the reserved labels of E0a
   are among them. *)
Theorem labels_b_distinct : (forall m, In m all_labels_b) /\ length all_labels_b = 20 /\
  NoDup (map labelB_ds all_labels_b ++ reserved_labelsB) /\
  (forall ds, In ds reserved_labels -> In ds (map labelB_ds new_labels ++ reserved_labelsB)).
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
Lemma labelB_short m : Enc fBytes (ascii_bytes (labelB_ds m)).
Proof.
  assert (forall m, length (ascii_bytes (labelB_ds m)) <= 32) as L
    by (intros [[]| | | | | |]; apply Nat.leb_le; reflexivity).
  exact (small_u64 _ (L m)).
Qed.
Lemma reservedB_other ds m : In ds reserved_labelsB ->
  ds <> labelB_ds m /\ Enc fBytes (ascii_bytes ds).
Proof.
  intro H. split.
  - intros ->. revert H. destruct m as [[]| | | | | |]; cbn; intuition discriminate.
  - apply small_u64, Nat.leb_le. cbn in H. intuition (subst; reflexivity).
Qed.
(* Equal objects have the same label and the same value. *)
Theorem C4_b s n : C4_codecB s n.
Proof.
  apply C4_any_holds; [exact labelB_inj|exact labelB_short|].
  intro m. exact (laws_c3 _ _ (laws_label_b True s m)).
Qed.

(* ---------- The reader of obj ---------- *)
(* C1, C2, and no value for an object with another label or with another number, in the form of
   Obj_codec. The content of such an object is a value of any type in any format. *)
Theorem Obj_b s n m :
  let F := fObj n (labelB_ds m) (labelB_fmt s m) in let d := dec (pObjB s n m) in
  C1 F d /\ C2 F d /\
  (forall n' ds A (G : Format A) v, ds <> labelB_ds m -> Enc fBytes (ascii_bytes ds) ->
     d (enc (fObj n' ds G) v) = None) /\
  (forall n' A (G : Format A) v, n' <> n -> NumberOk n -> NumberOk n' ->
     d (enc (fObj n' (labelB_ds m) G) v) = None).
Proof.
  intros F d.
  destruct (laws_lit True (enc fBytes (ascii_bytes (labelB_ds m)) ++ enc u64 n) _ _
    (laws_label_b True s m)) as [H1 H2].
  assert (C1 F d) as K1.
  { apply dec_c1. intros v r K. specialize (H1 I v r K). cbn [enc fObj F] in *.
    rewrite <- !app_assoc in *. exact H1. }
  assert (C2 F d) as K2.
  { apply dec_c2. intros b v r E. apply H2 in E as [K ->]. split; [exact K|]. cbn [enc fObj F].
    now rewrite <- !app_assoc. }
  split; [exact K1|]. split; [exact K2|]. split.
  - intros n' ds A G v D L. apply (refused F d _ K2). intros w _ E. cbn [enc fObj F] in E.
    destruct (laws_c3 _ _ (laws_bytes True) _ _ _ _ (labelB_short m) L E) as [X _].
    apply D. symmetry. now apply ascii_bytes_inj.
  - intros n' A G v D N N'. apply (refused F d _ K2). intros w _ E. cbn [enc fObj F] in E.
    apply app_inv_head in E.
    destruct (laws_c3 _ _ (laws_u64 True) _ _ _ _ N N' E) as [X _]. now apply D.
Qed.
(* The refusals for the objects of any scheme with the 20 labels, and for the five labels without a
   type with a value of any type. *)
Theorem other_objects_b s n m : let d := dec (pObjB s n m) in
  (forall s' n' m' v, m' <> m -> d (objB s' n' m' v) = None) /\
  (forall s' n' m' v, n' <> n -> NumberOk n -> NumberOk n' -> d (objB s' n' m' v) = None) /\
  (forall ds n' A (G : Format A) v, In ds reserved_labelsB -> d (enc (fObj n' ds G) v) = None).
Proof.
  intro d. destruct (Obj_b s n m) as (_ & _ & R1 & R2).
  assert (R : forall s' n' m' v, m' <> m -> d (objB s' n' m' v) = None).
  { intros s' n' m' v D. apply R1; [|apply labelB_short]. intro E. now apply D, labelB_inj. }
  split; [exact R|split].
  - intros s' n' m' v D N N'. destruct (string_dec (labelB_ds m') (labelB_ds m)) as [E|E].
    + apply labelB_inj in E. subst m'. now apply R2.
    + apply R. now intros ->.
  - intros ds n' A G v K. destruct (reservedB_other ds m K) as [D L]. now apply R1.
Qed.

(* ---------- Addresses ---------- *)
(* digest(m,v) is the d with BE_ℓ(d) = Hash(obj(m,v)), in the form of Digest_codec. *)
Theorem Digest_b s n Hash : HashOk s Hash -> forall m (v : LabelTyB m),
  Enc (dig s) (digestB s Hash n m v) /\ enc (dig s) (digestB s Hash n m v) = Hash (objB s n m v).
Proof.
  intros H m v. unfold digestB, dig. cbn [Enc enc]. pose proof (H (objB s n m v)) as L. split.
  - unfold bounded_digest, bounded_width. rewrite <- pow256, <- L. apply be_value_bound.
  - rewrite <- L at 1. apply be_be_value.
Qed.
(* The object under input-Rv tells a unit of gate_a, a unit of gate_b without a registry and every
   revision from one another. *)
Theorem input_Rv_tells_the_registry s n x x' : NumberOk n ->
  Enc (fOption (fOption (fRegistry s))) x -> Enc (fOption (fOption (fRegistry s))) x' ->
  objB s n (Old LInputRv) (n, x) = objB s n (Old LInputRv) (n, x') -> x = x'.
Proof.
  intros N X X' E. unfold objB in E. cbn [enc fObj] in E. do 2 apply app_inv_head in E.
  pose proof (laws_c3 _ _ (laws_label_b True s (Old LInputRv)) (n, x) (n, x') [] []
    (conj N X) (conj N X')) as K.
  rewrite !app_nil_r in K. destruct (K E) as [Q _]. now injection Q.
Qed.

(* ---------- The values of E0a keep their bytes ---------- *)
Theorem old_trans s tr :
  enc (fTransOutB s) (with_status tr (iota_st (tr_st tr)) (tr_vu tr)) = enc (fTransOut s) tr /\
  (Enc (fTransOutB s) (with_status tr (iota_st (tr_st tr)) (tr_vu tr)) <-> Enc (fTransOut s) tr).
Proof. now destruct tr as [? ? ? ? ? ? ? [] ? ? ? ? ?]. Qed.
Lemma old_reason w :
  enc fReasonB (Known_a w) = enc fReason w /\ (Enc fReasonB (Known_a w) <-> Enc fReason w).
Proof. now destruct w. Qed.
Lemma old_decision s d : enc (fDecisionB s) (iota_dec d) = enc (fDecision s) d /\
  (Enc (fDecisionB s) (iota_dec d) <-> Enc (fDecision s) d).
Proof.
  destruct d as [q|tr|w]; cbn [iota_dec enc Enc fDecisionB fDecision fSum]; [now split| |].
  - destruct (old_trans s tr) as [-> E]. now split.
  - destruct (old_reason w) as [-> E]. now split.
Qed.
(* enc(ι(U)) = enc(U) for every U, without a condition Enc. *)
Theorem E0a_keeps_its_bytes s U : enc (fUnitB s) (iota U) = enc (fUnit s) U /\
  (Enc (fUnitB s) (iota U) <-> Enc (fUnit s) U).
Proof.
  destruct U as [h items|w]; cbn [iota enc Enc fUnitB fUnit fSum].
  2: { destruct (old_reason w) as [-> E]. now split. }
  set (f := fun x => mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x))).
  change (on_items iota_dec items) with (map f items).
  assert (forall x, enc (fItemB s) (f x) = enc (fItem s) x /\
    (Enc (fItemB s) (f x) <-> Enc (fItem s) x)) as X.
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
  - change ((Enc (fHeader s) h /\ bounded (length (map f items)) /\
        Forall (Enc (fItemB s)) (map f items))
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

(* So they keep their addresses. *)
Theorem E0a_keeps_its_addresses s Hash n :
  (forall U, digestB s Hash n (Old LUnit) (iota U) = digest s Hash n LUnit U) /\
  (forall tr, digestB s Hash n (Old LTranslation) (with_status tr (iota_st (tr_st tr)) (tr_vu tr)) =
     digest s Hash n LTranslation tr) /\
  dRv s Hash n None = mkId (digest s Hash n LInputRv (n, None)).
Proof.
  split; [|split; [|reflexivity]].
  - intro U. exact (f_equal (fun b => be_value (Hash
      (enc fBytes (ascii_bytes (label_ds LUnit)) ++ enc u64 n ++ b)))
      (proj1 (E0a_keeps_its_bytes s U))).
  - intro tr. exact (f_equal (fun b => be_value (Hash
      (enc fBytes (ascii_bytes (label_ds LTranslation)) ++ enc u64 n ++ b)))
      (proj1 (old_trans s tr))).
Qed.

(* ---------- ENC_b ---------- *)
Lemma report_enc s g w rp : Enc (fRegistry s) g -> In (RowR w rp) (reg_rows g) ->
  Enc (fReport s) rp.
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
(* The second pass keeps Enc. No condition on claim: it does not enter the output. *)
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
      Enc (fDecisionB s) (dec_b p pi rv t items (item_dec x))).
    destruct (item_dec x) as [q|tr|w]; cbn [dec_b]; [now intro| |now destruct w].
    destruct (basis_in items (tr_qref tr)) as [q|]; [|now intro].
    destruct (st_b p pi rv (cc_of q tr) t) as [[]|st] eqn:S; [now intro|now intro|].
    intros (T1 & T2 & T3 & T4 & T5 & T6 & T7 & _ & T9 & T10 & T11 & T12 & T13).
    symmetry in S. apply status_ref in S.
    destruct rv as [g|]; [|destruct st; destruct S as [? [[? _] _]]; easy].
    pose proof (status_enc p pi s g _ t st Kr S) as T8.
    pose proof (le_u64 _ _ (proj1 (end_ok p pi (Some g) (cc_of q tr) t (tr_vu tr))) T13)
      as T13'.
    exact (conj T1 (conj T2 (conj T3 (conj T4 (conj T5 (conj T6 (conj T7 (conj T8 (conj T9
      (conj T10 (conj T11 (conj T12 T13')))))))))))).
Qed.
Theorem ENC_b p pb e rv u : R_ENC_b p e rv u (gate_b p pb e rv u).
Proof.
  unfold R_ENC_b. intros E1 E2 E3 E4 E5 E6 E7 E8 K. apply review_enc.
  - exact (ENC_holds p e u E1 E2 E3 E4 E5 E6 E7 E8).
  - now destruct rv.
Qed.

(* ---------- The CC of a released translation ---------- *)
(* In an encodable unit of gate_b, and of gate_a, the CC of every translation is encodable. *)
Theorem released_claims_are_encodable s U i tr cc : Enc (fUnitB s) U -> ReleasesB U i tr cc ->
  Enc (fCC s) cc.
Proof.
  intros K (h & items & x & j & q & -> & I & D & J & ->). destruct K as [_ [_ F]].
  rewrite Forall_forall in F. pose proof (F _ (nth_error_In _ _ I)) as (_ & _ & T).
  change (Enc (fDecisionB s) (ib_dec x)) in T. rewrite D in T.
  pose proof (F _ (nth_error_In _ _ J)) as (_ & _ & Q).
  destruct T as (_ & _ & T3 & T4 & T5 & T6 & T7 & _ & _ & T10 & T11 & T12 & _).
  destruct Q as (_ & Q2 & _).
  exact (conj T3 (conj T4 (conj T5 (conj Q2 (conj T6 (conj T7 (conj T10 (conj T11 T12)))))))).
Qed.
Theorem released_claims_are_encodable_a s U i tr cc : Enc (fUnit s) U -> Releases U i tr cc ->
  Enc (fCC s) cc.
Proof.
  intros K (h & items & x & j & q & -> & I & D & J & ->). destruct K as [_ [_ F]].
  rewrite Forall_forall in F. pose proof (F _ (nth_error_In _ _ I)) as (_ & _ & T).
  change (Enc (fDecision s) (item_dec x)) in T. rewrite D in T.
  pose proof (F _ (nth_error_In _ _ J)) as (_ & _ & Q).
  destruct T as (_ & _ & T3 & T4 & T5 & T6 & T7 & _ & _ & T10 & T11 & T12 & _).
  destruct Q as (_ & Q2 & _).
  exact (conj T3 (conj T4 (conj T5 (conj Q2 (conj T6 (conj T7 (conj T10 (conj T11 T12)))))))).
Qed.
(* So one claim for two different CC is a collision of Hash, by the same laws
   as C4. *)
Theorem one_claim_two_translations s n Hash cc cc' : HashOk s Hash ->
  Enc (fCC s) cc -> Enc (fCC s) cc' -> claim_id s Hash n cc = claim_id s Hash n cc' -> cc <> cc' ->
  objB s n LClaim cc <> objB s n LClaim cc' /\
  Hash (objB s n LClaim cc) = Hash (objB s n LClaim cc').
Proof.
  intros H K K' E D. split.
  - intro O. apply D. unfold objB in O. cbn [enc fObj] in O. do 2 apply app_inv_head in O.
    pose proof (laws_c3 _ _ (laws_label_b True s LClaim) cc cc' [] [] K K') as Q.
    rewrite !app_nil_r in Q. exact (proj1 (Q O)).
  - destruct (Digest_b s n Hash H LClaim cc) as [_ <-], (Digest_b s n Hash H LClaim cc') as [_ <-].
    injection E as ->. reflexivity.
Qed.

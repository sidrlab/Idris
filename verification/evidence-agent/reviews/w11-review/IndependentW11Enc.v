(* Independent W11 definitions review: the relations R_ENC and R_ENC3 of
   CodecSpec.v at 25a449952ffb4ca585c18e4ae46d73dabe0ab4a4 are not refuted by
   gate_a. ENC is first proved for every admissible V (declarative layer), then
   T4 supplies gate_a p e u. Not a W11 module. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec ManifestSpec
  BoundarySpec PolicySpec PageSpec InputSpec PepSpec SegSpec AdmissibleA CodecSpec IndependentW11.
From Idris Require GateA GateASound.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow be.

Lemma bounded_le n m : n <= m -> bounded m -> bounded n.
Proof. unfold bounded, bounded_width. lia. Qed.
Lemma utf8len_app x y : utf8len (x ++ y) = utf8len x + utf8len y.
Proof. induction x as [|c x IH]; [reflexivity|]. simpl. rewrite IH. lia. Qed.
Lemma compress_in {A} (eqb : A -> A -> bool) l : forall x, In x (compress eqb l) -> In x l.
Proof.
  induction l as [|a [|b l] IH]; intros x H; [exact H|exact H|].
  simpl in H. destruct (eqb a b); [right; now apply IH|].
  destruct H as [->|H]; [now left|right; now apply IH].
Qed.
Lemma compress_length {A} (eqb : A -> A -> bool) l : length (compress eqb l) <= length l.
Proof.
  induction l as [|a [|b l] IH]; [simpl; lia|simpl; lia|].
  simpl compress. simpl length in *. destruct (eqb a b); simpl; lia.
Qed.
Lemma sorted_above ids : forall x, StrictlySorted AnchorLt (x :: ids) ->
  forall y, In y ids -> AnchorLt x y.
Proof.
  induction ids as [|a ids IH]; intros x H y [].
  - subst. apply H.
  - destruct H as [H J]. specialize (IH a J y H0). unfold AnchorLt in *. lia.
Qed.
Lemma sorted_nodup ids : StrictlySorted AnchorLt ids -> NoDup ids.
Proof.
  induction ids as [|x ids IH]; intro H; constructor.
  - intro J. apply (sorted_above ids x H) in J. unfold AnchorLt in J. lia.
  - apply IH. destruct ids; [exact I|apply H].
Qed.
Lemma segs_count gs n : Partition gs n -> length gs <= n.
Proof.
  intros [H [_ [J K]]].
  assert (forall k g, nth_error gs k = Some g -> k <= seg_off g) as P.
  { induction k as [|k IH]; intros g E; [lia|].
    destruct (nth_error gs k) as [f|] eqn:F.
    - specialize (IH f eq_refl). specialize (J k f g F E). lia.
    - apply nth_error_None in F. assert (S k < length gs) by (apply nth_error_Some; congruence). lia. }
  destruct (nth_error gs (length gs - 1)) as [g|] eqn:E.
  - pose proof (P _ g E). apply nth_error_In in E. apply H in E. lia.
  - apply nth_error_None in E. destruct gs; [contradiction|simpl in E; lia].
Qed.

Section Env.
Variables (p : GateParams) (e : Env).
Let s := gp_scheme p.
Let m := env_m e.
Let pi := env_policy e.
Let t := env_t e.
Hypothesis Hkid : forall m, Enc (did s) (gp_kid p m).
Hypothesis Htgt : forall b gs g, gp_parseT p b = Some gs -> In g gs -> bounded (utf8len (seg_tgt g)).
Hypothesis Hrec : forall r, In r (env_o e) -> Enc (fRecord s) r.
Variable sk : Sk.
Hypothesis Adm : AdmUnit p m pi (env_c e) t sk.

Lemma pi_bounded : bounded_policy s pi /\ bounded (iss pi + ttl pi).
Proof. destruct Adm as [_ [[_ [_ [_ H]]] _]]. exact H. Qed.
Lemma t_bounded : bounded t.
Proof.
  destruct Adm as [_ [_ [F _]]]. unfold Fresh in F. eapply bounded_le; [|apply pi_bounded]. lia.
Qed.
Lemma page_area x preq rv st n pg : bounded_item s x ->
  (exists i ev off len, x = SQ i ev off len preq) -> bounded n ->
  PageOK m pi t preq rv st n pg -> Enc (fPageSt s) pg.
Proof.
  intros B [i [ev [off [len ->]]]] N H. destruct Adm as [[[_ KA] [_ [_ [_ [_ [_ [_ K]]]]]]] _].
  destruct K as [_ [_ [La [_ Fa]]]]. rewrite Forall_forall in Fa.
  destruct preq as [pr|]; [|change (pg = NoClaim) in H; subst pg; exact I]. destruct B as [_ [_ [_ [_ Bf]]]].
  destruct H as [[ps [ids [-> [_ [[gs [L [P ->]]] [S C]]]]]]|[-> _]]; [|exact Bf].
  split; [exact Bf|]. split; [split|split; [split|exact S]].
  - eapply bounded_le; [|exact N]. rewrite <- L. apply compress_length.
  - apply Forall_forall. intros g G. apply compress_in, In_nth_error in G as [k G].
    destruct (P k g G) as [a [[Ia _] [_ <-]]]. apply Fa in Ia. unfold bounded_anchor in Ia. simpl. tauto.
  - eapply bounded_le; [|exact La]. rewrite <- (length_map aid).
    apply NoDup_incl_length; [now apply sorted_nodup|]. intros y Y.
    apply C in Y as [a [[Ia _] [<- _]]]. now apply in_map.
  - apply Forall_forall. intros y Y. apply C in Y as [a [[Ia _] [<- _]]].
    apply Fa in Ia. apply Ia.
Qed.
Lemma quote_area x q : bounded_item s x -> AdmQ p m pi (env_c e) t x q -> Enc (fQuoteOut s) q.
Proof.
  destruct x as [i ev off len preq| |]; [|contradiction..].
  intros B [en [[Ie [Eid _]] [[_ Le] [[y [z [Ex [Ly Lt]]]] [_ [_ [_ [A7 [A8 A9]]]]]]]]].
  pose proof B as B'. destruct B' as [Bi [Be [Bo [Bn _]]]].
  destruct A7 as [E1 [E2 [E3 [E4 [E5 [E6 [E7 [E8 [E9 E10]]]]]]]]].
  destruct pi_bounded as [Bp Bd].
  destruct Adm as [[_ [K2' [K3' [_ [_ [_ [_ K]]]]]]] _].
  destruct (K2' en Ie) as [Vt _]. destruct (K3' en Ie) as [_ [Bh _]].
  destruct K as [_ [_ [_ [Fe _]]]]. rewrite Forall_forall in Fe. specialize (Fe en Ie).
  unfold bounded_entry in Fe.
  cut (Enc sid (q_pid q) /\ Enc fText (q_txt q) /\ Enc (did s) (q_ev q) /\
    Enc u64 (q_off q) /\ Enc u64 (q_len q) /\ Enc (did s) (q_rev q) /\ Enc (did s) (q_obj q) /\
    Enc (did s) (q_orig q) /\ Enc u64 (q_aoff q) /\ Enc (did s) (q_kid q) /\ Enc (did s) (q_ppid q) /\
    Enc (fPageSt s) (q_page q) /\ Enc u64 (q_vu q)); [intro H; exact H|].
  unfold AQ8 in A8. apply (page_area (SQ i ev off len preq)) in A8; [|exact B|eauto|exact Bn].
  destruct A9 as [v0 [[V0 _] [V1 _]]].
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10. repeat split; try exact A8; try tauto.
  - rewrite Ex in Vt. apply Forall_app in Vt as [_ Vt]. now apply Forall_app in Vt.
  - eapply (bounded_le _ (utf8len (txt en))); [|apply Fe].
    rewrite Ex, !utf8len_app. lia.
  - eapply bounded_le; [|exact Bh]. unfold hi. lia.
  - apply Hkid.
  - apply Bp.
  - eapply bounded_le; [|exact Bd]. lia.
Qed.
Lemma trans_area payload items i x tr :
  (forall j q id, nth_error items j = Some (mkItem id KQ (DQ q)) -> Enc (fQuoteOut s) q) ->
  bounded_item s x -> AdmT_a p e payload items i x tr -> Enc (fTransOut s) tr.
Proof.
  destruct x as [|id qr|]; [contradiction| |contradiction].
  intros Q [Bi Bq] [j [q [b [tp [r [src [vT [vD [[_ Nj] [_ [[_ [Ir _]] [_ [A5 [A6 [_ A8]]]]]]]]]]]]]]].
  specialize (Q j q qr Nj). specialize (Hrec r Ir). destruct A6 as [Pt [_ [_ Sg]]].
  assert (Enc sid (q_pid q) /\ Enc fText (q_txt q) /\ Enc (did s) (q_ev q) /\
    Enc u64 (q_off q) /\ Enc u64 (q_len q) /\ Enc (did s) (q_rev q) /\ Enc (did s) (q_obj q) /\
    Enc (did s) (q_orig q) /\ Enc u64 (q_aoff q) /\ Enc (did s) (q_kid q) /\ Enc (did s) (q_ppid q) /\
    Enc (fPageSt s) (q_page q) /\ Enc u64 (q_vu q)) as Q' by exact Q. clear Q.
  assert (Enc (did s) (rec_id r) /\ Enc fOp (rec_op r) /\ Enc sid (rec_subj r) /\
    Enc (did s) (rec_obj r) /\ Enc sid (rec_ter r) /\ Enc sid (rec_pur r) /\ Enc u64 (rec_aoff r) /\
    Enc u64 (rec_len r) /\ Enc sid (rec_tlang r) /\ Enc (fOption (did s)) (rec_gl r) /\
    Enc sid (rec_prov r) /\ Enc sid (rec_mver r) /\ Enc (did s) (rec_reqd r) /\
    Enc fBytes (rec_resp r) /\ Enc u64 (rec_top r) /\ Enc (did s) (rec_ppid r)) as R by exact Hrec.
  assert (Enc (fList fSeg) (tr_segs tr)) as G.
  { split; [eapply bounded_le; [exact (segs_count _ _ Pt)|apply Q']|].
    apply Forall_forall. intros g Ig. destruct (proj1 Pt g Ig) as [_ Bg].
    cut (Enc u64 (seg_off g) /\ Enc u64 (seg_len g) /\ Enc fText (seg_tgt g)); [intro H; exact H|].
    assert (bounded (q_len q)) as Bl by apply Q'.
    split; [|split; [|split]].
    - eapply bounded_le; [|exact Bl]. lia.
    - eapply bounded_le; [|exact Bl]. lia.
    - apply Sg, Ig.
    - exact (Htgt _ _ g A5 Ig). }
  rewrite A8. cut (Enc sid id /\ Enc sid qr /\ Enc (did s) (q_rev q) /\ Enc u64 (q_aoff q) /\
    Enc u64 (q_len q) /\ Enc sid (rec_tlang r) /\ Enc (fList fSeg) (tr_segs tr) /\ Enc fTSt Unreviewed /\
    Enc (did s) (rec_id r) /\ Enc sid (rec_prov r) /\ Enc sid (rec_mver r) /\
    Enc (fOption (did s)) (rec_gl r) /\ Enc u64 (Nat.min (Nat.min vT vD) (q_vu q)));
    [intro H; exact H|].
  assert (Enc u64 (Nat.min (Nat.min vT vD) (q_vu q))) as V
    by (eapply bounded_le; [|apply Q']; lia).
  assert (Enc fTSt Unreviewed) as U by exact I. tauto.
Qed.
Lemma kind_area x : bounded_item s x -> Enc fKind (kind x).
Proof. destruct x; intros [B C]; [exact I|exact C|apply C]. Qed.
Theorem unit_area payload h items :
  h = mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) (env_c e) t ->
  map (fun item => (item_pid item, item_kind item)) items = map (fun x => (pid x, kind x)) (sk_items sk) ->
  (forall i item x, nth_error items i = Some item -> nth_error (sk_items sk) i = Some x ->
    (forall q, item_dec item = DQ q -> AdmQ p m pi (env_c e) t x q) /\
    (forall tr, item_dec item = DT tr -> AdmT_a p e payload items i x tr)) ->
  Enc (fUnit s) (UnitOk h items).
Proof.
  intros -> E H. destruct Adm as [_ [_ [_ [C [_ [_ [[Bu [Bn Bi]] _]]]]]]].
  rewrite Forall_forall in Bi.
  assert (forall i item, nth_error items i = Some item -> exists x,
    nth_error (sk_items sk) i = Some x /\ item_pid item = pid x /\ item_kind item = kind x) as N.
  { intros i item J. apply (f_equal (fun l => nth_error l i)) in E.
    rewrite !nth_error_map, J in E. destruct (nth_error (sk_items sk) i) as [x|]; [|discriminate].
    exists x. simpl in E. injection E as E1 E2. auto. }
  assert (forall j q id, nth_error items j = Some (mkItem id KQ (DQ q)) -> Enc (fQuoteOut s) q) as Q.
  { intros j q id J. destruct (N j _ J) as [x [Jx _]]. destruct (H j _ x J Jx) as [A _].
    apply (quote_area x q); [apply Bi; now apply nth_error_In in Jx|now apply A]. }
  split; [|split].
  - cut (Enc sid (sk_uid sk) /\ Enc (did s) (gp_kid p m) /\ Enc (did s) (policy_id pi) /\
      Enc (fContext s) (env_c e) /\ Enc u64 t); [intro K; exact K|].
    split; [exact Bu|]. split; [apply Hkid|]. split; [apply pi_bounded|].
    split; [now apply area_context|exact t_bounded].
  - apply (f_equal (@length _)) in E. rewrite !length_map in E. simpl. unfold s in *. now rewrite E.
  - apply Forall_forall. intros item I'. apply In_nth_error in I' as [i J].
    destruct (N i item J) as [x [Jx [Ep Ek]]]. pose proof (H i item x J Jx) as [HQ HT].
    assert (bounded_item s x) as B by (apply Bi; now apply nth_error_In in Jx).
    cut (Enc sid (item_pid item) /\ Enc fKind (item_kind item) /\ Enc (fDecision s) (item_dec item));
      [intro K; exact K|].
    rewrite Ep, Ek. split; [apply B|]. split; [now apply kind_area|].
    destruct (item_dec item) as [q|tr|w].
    + apply (quote_area x q); [exact B|now apply HQ].
    + apply (trans_area payload items i x tr); [exact Q|exact B|now apply HT].
    + change (Enc fReason w). destruct w; exact I.
Qed.
End Env.

(* For every V, not only for the output of gate_a. *)
Theorem ENC3_admissible : forall p e u V, Admissible_a p e u V -> R_ENC3 p e V.
Proof.
  intros p e u V A Hkid Htgt Hrec. destruct V as [h items|w]; [|destruct w; exact I].
  destruct (A h items eq_refl) as [sk [_ [Adm [Eh [Em H]]]]].
  apply (unit_area p e Hkid Htgt Hrec sk Adm (pay u) h items Eh Em).
  intros i item x J K. destruct (H i item x J K) as [HQ [HT _]]. now split.
Qed.
Theorem ENC3 : forall p e u, R_ENC3 p e (GateA.gate_a p e u).
Proof. intros p e u. apply (ENC3_admissible p e u), GateASound.T4. Qed.
Theorem ENC : forall p e u, R_ENC p e u (GateA.gate_a p e u).
Proof.
  intros p e u [K [_ [_ G]]] _ _ _ [_ O] _ _ _. apply (ENC3 p e u).
  - exact K.
  - intros b gs g E I'. apply G in E as [_ E]. rewrite Forall_forall in E. apply E in I'.
    exact (proj2 (proj2 (proj2 I'))).
  - now apply Forall_forall.
Qed.
Print Assumptions ENC3_admissible.
Print Assumptions ENC3.
Print Assumptions ENC.

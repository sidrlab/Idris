(* W9. What gate_b keeps of the unit of gate_a and what an observer sees of it: hiQ and view of a unit
   of E0a, the label, T7_b with Lemma 13.4.1 and T7-view, CONS (1)-(4), and PART for the whole unit, all of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63), for every registry and every
   parameter. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types GenericSpec InputSpec GateA TheoremsT7 ViewSpec
  HiQSpec ReviewSpec AdmissibleB ViewSpecB StatementsB ReviewAlg ReviewRefl GateB TheoremsStatus
  GateBSound FirstFailureB.
Import ListNotations.

(* ---------- The observations of a unit of E0a ---------- *)
Theorem hiQ_of_iota U : hiQ_b (iota U) = iota_hi (hiQ U).
Proof.
  destruct U as [h items|w]; [|reflexivity]. cbn [iota hiQ_b hiQ iota_hi]. f_equal.
  unfold on_items. rewrite !map_map. apply map_ext. now intros [id [|qr|g] d].
Qed.
Lemma view_with_iota (f : Item -> Block) (f' : ItemB -> BlockB) items h :
  (forall x, In x items -> f' (mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x))) =
     iota_blk (f x)) ->
  view_with_b f' (UnitOkB h (on_items iota_dec items)) = iota_view (view_with f (UnitOk h items)).
Proof.
  intro F. unfold view_with_b, view_with, iota_view, on_items. cbn [fst snd]. f_equal.
  assert (forall (g : ItemB -> bool) (g' : Item -> bool) l,
    (forall x, g (mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x))) = g' x) ->
    filter g (map (fun i => mkItemB (item_pid i) (item_kind i) (iota_dec (item_dec i))) l) =
    map (fun i => mkItemB (item_pid i) (item_kind i) (iota_dec (item_dec i))) (filter g' l)) as Fi.
  { intros g g' l E. induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. rewrite E, IH.
    now destruct (g' x). }
  rewrite (Fi is_head_b is_head) by (now intros [id [|qr|g] d]). rewrite !map_map.
  apply map_ext_in. intros x I. apply filter_In in I. destruct I as [I _]. cbn [head tail ib_pid].
  f_equal; [now apply F|]. rewrite (Fi _ (refers_to (item_pid x))) by reflexivity. rewrite !map_map.
  apply map_ext_in. intros y J. apply filter_In in J. now apply F.
Qed.
Theorem view_of_iota U : view_b (iota U) = iota_view (view U).
Proof.
  destruct U as [h items|w]; [|reflexivity]. apply view_with_iota. intros x _.
  unfold blk_b, blk. cbn [ib_dec ib_pid ib_kind].
  destruct (item_dec x) as [q|[? ? ? ? ? ? ? [] ? ? ? ? ?]|w]; reflexivity.
Qed.
Theorem view_t_of_iota U td : view_t_b (iota U) td = iota_view (view_t U td).
Proof.
  destruct U as [h items|w]; [|reflexivity]. apply view_with_iota. intros x _.
  unfold blk_t_b, blk_t, blk_b, blk. cbn [ib_dec ib_pid ib_kind].
  destruct (item_dec x) as [q|[? ? ? ? ? ? ? [] ? ? ? ? v]|w]; [|
    |reflexivity]; cbn [iota_dec with_status tr_vu tb_vu TB_of_b TB_of trb_vu].
  - now destruct (qb_vu (QB_of q) <=? td).
  - now destruct (v <=? td).
Qed.

(* ---------- The label ---------- *)
Definition same_proto (x y : ProtoId) : bool := if id_eq_dec x y then true else false.
Lemma compress_protocols V : StrictlySorted PairLt V ->
  let l := compress same_proto (map fst V) in
  StrictlySorted (fun x y : ProtoId => id_nat x < id_nat y) l /\
  (forall pr, In pr l <-> In pr (map fst V)) /\
  forall x r, map fst V = x :: r -> exists r', l = x :: r'.
Proof.
  induction V as [|a [|b V] IH]; intros S l; subst l.
  - split; [exact I|]. split; [reflexivity|discriminate].
  - split; [exact I|]. split; [reflexivity|]. intros x r E. now exists r.
  - destruct S as [Lt S]. destruct (IH S) as (So & In' & Hd).
    destruct (Hd (fst b) (map fst V) eq_refl) as [r' R].
    change (map fst (a :: b :: V)) with (fst a :: map fst (b :: V)).
    change (compress same_proto (fst a :: map fst (b :: V))) with
      (if same_proto (fst a) (fst b) then compress same_proto (map fst (b :: V))
       else fst a :: compress same_proto (map fst (b :: V))).
    assert (same_proto (fst a) (fst b) = true <-> fst a = fst b) as Q
      by (unfold same_proto; now destruct (id_eq_dec (fst a) (fst b))).
    destruct (same_proto (fst a) (fst b)).
    + split; [exact So|]. split.
      * intro pr. rewrite In'. cbn [map In]. rewrite (proj1 Q eq_refl). tauto.
      * intros x r H. injection H as <- _. exists r'. rewrite (proj1 Q eq_refl). exact R.
    + split; [|split].
      * rewrite R in So |- *. split; [|exact So]. destruct Lt as [Lt|[Lt _]]; [exact Lt|].
        now apply Q in Lt.
      * intro pr. cbn [In]. now rewrite In'.
      * intros x r H. injection H as <- _. eexists. reflexivity.
Qed.
Theorem label_names_the_protocols p pi rv cc t V :
  Status p pi rv cc t (Admitted_as (Reviewed V)) -> exists l, lab_b (Reviewed V) = ReviewedBy l /\
    l <> [] /\ CanonSet (fun x y : ProtoId => id_nat x < id_nat y) l (fun pr => exists id, In (pr, id) V).
Proof.
  intros [g [_ [_ [N [S _]]]]]. destruct (compress_protocols V S) as (So & In' & Hd).
  eexists. split; [reflexivity|]. split; [|split; [exact So|]].
  - destruct V as [|a V]; [easy|]. destruct (Hd (fst a) (map fst V) eq_refl) as [r E].
    intro F. change (compress same_proto (map fst (a :: V)) = []) in F. now rewrite F in E.
  - intro pr. transitivity (In pr (map fst V)); [exact (In' pr)|]. rewrite in_map_iff.
    split; [intros [[pr' id] [<- I]]; now exists id|]. intros [id I]. now exists (pr, id).
Qed.

(* ---------- T7_b ---------- *)
(* The quotes of gate_b are those of gate_a. *)
Theorem reviews_keep_hiQ p pb e rv u : hiQ_b (gate_b p pb e rv u) = iota_hi (hiQ (gate_a p e u)).
Proof.
  unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review hiQ_b hiQ iota_hi]. f_equal. unfold on_items. rewrite !map_map. apply map_ext_in.
  intros x I. apply In_nth_error in I. destruct I as [i I].
  pose proof (trans_basis p e u h items i x) as T.
  destruct x as [id [|qr|g] d]; cbn [hi_item_b hi_item iota_hi_item item_kind] in *;
    [|reflexivity|]; destruct d as [q|tr|w]; try reflexivity;
    destruct (T tr G I eq_refl) as [K _]; discriminate K.
Qed.
(* The two units share 𝒫, M, Π, c and t. claim, sig_ok, H, O, Rv and u may differ. *)
Theorem T7_b p pb1 pb2 M Pi c t H1 H2 O1 O2 rv1 rv2 u1 u2 :
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  hiQ_b (gate_b p pb1 (mkEnv M Pi H1 O1 c t) rv1 u1) =
  hiQ_b (gate_b p pb2 (mkEnv M Pi H2 O2 c t) rv2 u2).
Proof. intro D. rewrite !reviews_keep_hiQ. f_equal. now apply T7. Qed.

(* Lemma 13.4.1: a quote depends on its own element of the skeleton only. *)
Theorem L13_4_1_b p pb M Pi H O c t rv u h items sk i id ev off len pr :
  gate_b p pb (mkEnv M Pi H O c t) rv u = UnitOkB h items -> gp_dec_sk p (sb u) = Some sk ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) -> exists x, nth_error items i = Some x /\
    ib_dec x = iota_dec (admitQ p M Pi c t id ev off len pr).
Proof.
  intros G D S. destruct (review_ok _ _ _ _ _ _ _ G) as [la [Ga ->]].
  destruct (L13_4_1 p M Pi H O c t u h la sk i id ev off len pr Ga D S) as (x & N & Dx).
  eexists. rewrite on_items_nth, N. split; [reflexivity|]. cbn [ib_dec]. rewrite Dx.
  pose proof (admitQ_dec p M Pi c t id ev off len pr _ eq_refl) as K.
  now destruct (admitQ p M Pi c t id ev off len pr).
Qed.

(* The heads of the groups and the shape are those of the unit of gate_a. *)
Lemma view_of_a p pb e rv u :
  map fst (snd (view_b (gate_b p pb e rv u))) = map iota_blk (map head (snd (view (gate_a p e u)))) /\
  shape_b (view_b (gate_b p pb e rv u)) = HiQSpec.shape (view (gate_a p e u)).
Proof.
  unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|now split].
  cbn [review]. set (f := dec_b pb (env_policy e) rv (env_t e) items).
  set (g := fun i => mkItemB (item_pid i) (item_kind i) (f (item_dec i))).
  change (on_items f items) with (map g items).
  assert (forall l, filter is_head_b (map g l) = map g (filter is_head l)) as Fh.
  { induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. rewrite IH.
    now destruct x as [? [|?|?] ?]. }
  assert (forall k l, filter (refers_to_b k) (map g l) = map g (filter (refers_to k) l)) as Fr.
  { induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. rewrite IH.
    change (refers_to_b k (g x)) with (refers_to k x). now destruct (refers_to k x). }
  assert (forall x, In x items -> is_head x = true -> blk_b (g x) = iota_blk (blk x)) as Hd.
  { intros x I H. apply In_nth_error in I. destruct I as [i I]. unfold blk_b, blk, g, f.
    cbn [ib_dec ib_pid ib_kind]. destruct (item_dec x) as [q|tr|w] eqn:D; try reflexivity.
    destruct (trans_basis p e u h items i x tr G I D) as [K _]. unfold is_head in H.
    now rewrite K in H. }
  assert (forall x, In x items -> pid_of_b (blk_b (g x)) = pid_of (blk x)) as Pd.
  { intros x I. pose proof (gate_pids p e u h items G x I) as P. apply In_nth_error in I.
    destruct I as [i I]. rewrite P. unfold blk in P. unfold blk_b, g, f. cbn [ib_dec ib_pid].
    destruct (item_dec x) as [q|tr|w] eqn:D; cbn [dec_b pid_of_b]; [exact P| |reflexivity].
    destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & _ & B & _). rewrite B.
    destruct (st_b _ _ _ _ _); [reflexivity|exact P]. }
  unfold view_b, view_with_b, view, view_with. cbn [snd]. rewrite Fh, !map_map. split.
  - apply map_ext_in. intros x I. apply filter_In in I. cbn [fst head]. now apply Hd.
  - unfold shape_b, HiQSpec.shape. cbn [snd]. rewrite !map_map. apply map_ext_in. intros x I.
    apply filter_In in I. cbn [fst snd head tail]. rewrite (Pd x (proj1 I)). f_equal.
    change (ib_pid (g x)) with (item_pid x). rewrite Fr, !map_map. apply map_ext_in. intros y J.
    apply filter_In in J. exact (Pd y (proj1 J)).
Qed.
(* T7-view: the heads of the groups and the shape. *)
Theorem T7_view_b p pb1 pb2 M Pi c t H1 H2 O1 O2 rv1 rv2 u1 u2 :
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  let V1 := view_b (gate_b p pb1 (mkEnv M Pi H1 O1 c t) rv1 u1) in
  let V2 := view_b (gate_b p pb2 (mkEnv M Pi H2 O2 c t) rv2 u2) in
  map fst (snd V1) = map fst (snd V2) /\ shape_b V1 = shape_b V2.
Proof.
  intros D V1 V2. destruct (T7_view p M Pi c t H1 H2 O1 O2 u1 u2 D) as [Hd Sh].
  destruct (view_of_a p pb1 (mkEnv M Pi H1 O1 c t) rv1 u1) as [A1 B1].
  destruct (view_of_a p pb2 (mkEnv M Pi H2 O2 c t) rv2 u2) as [A2 B2].
  subst V1 V2. now rewrite A1, A2, B1, B2, Hd, Sh.
Qed.

(* ---------- CONS ---------- *)
Theorem CONS_1 p pb e g u : reg_ppid g = policy_id (env_policy e) -> NoReports pb g (gate_a p e u) ->
  gate_b p pb e (Some g) u = iota (gate_a p e u).
Proof.
  intros P N. unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review iota]. f_equal. unfold on_items. apply map_ext_in. intros x I. f_equal.
  destruct (item_dec x) as [q|tr|w] eqn:D; [reflexivity| |reflexivity].
  apply In_nth_error in I. destruct I as [i I].
  destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & J & B & _).
  assert (Releases (UnitOk h items) i tr (cc_of q tr)) as Rl by (now exists h, items, x, j, q).
  cbn [dec_b]. rewrite B.
  assert (Status pb (env_policy e) (Some g) (cc_of q tr) (env_t e) (Admitted_as Unreviewed_b)) as S.
  { exists g. split; [now split|]. split; intros [r A].
    - destruct A as [[w [[R C] _]] _]. exact (N i tr _ w r Rl R C).
    - destruct A as [[w [[R C] _]] _]. exact (N i tr _ w r Rl R C). }
  pose proof (end_unreviewed _ _ _ _ _ (tr_vu tr) _ S (end_ok _ _ _ _ _ _)) as E.
  apply status_ref in S. rewrite <- S, E. now destruct tr as [? ? ? ? ? ? ? [] ? ? ? ? ?].
Qed.
(* In particular, for a registry without reports. *)
Corollary CONS_1_no_reports p pb e g u : reg_ppid g = policy_id (env_policy e) ->
  (forall w rp, ~ In (RowR w rp) (reg_rows g)) -> gate_b p pb e (Some g) u = iota (gate_a p e u).
Proof. intros P N. apply CONS_1; [exact P|]. intros i tr cc w rp _ I. destruct (N w rp I). Qed.
Theorem CONS_2 p pb e rv u : hiQ_b (gate_b p pb e rv u) = hiQ_b (iota (gate_a p e u)).
Proof. now rewrite reviews_keep_hiQ, hiQ_of_iota. Qed.
Theorem CONS_3 p pb e rv u : KeepsUnreviewed (gate_a p e u) (gate_b p pb e rv u).
Proof.
  intros h itemsb i y tr G N D U. destruct y as [id k d]. cbn [ib_dec] in D. subst d.
  destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N) as (items & ta & j & q & Ga & I & E & _ & _ & _ & S & V).
  rewrite U in S. pose proof (end_unreviewed _ _ _ _ _ _ _ S V) as Vu.
  exists items. split; [exact Ga|]. rewrite on_items_nth, I.
  cbn [option_map item_pid item_kind item_dec iota_dec].
  do 3 f_equal. rewrite E, U, Vu. now destruct ta as [? ? ? ? ? ? ? [] ? ? ? ? ?].
Qed.
Theorem CONS_4 p pb e rv u : OnlyTranslations (gate_a p e u) (gate_b p pb e rv u).
Proof.
  split.
  - intro why. unfold gate_b. destruct (gate_a p e u) as [h items|w]; cbn [review]; split.
    + discriminate.
    + intros (w & _ & F). discriminate F.
    + intro E. injection E as <-. now exists w.
    + intros (w' & -> & F). now injection F as ->.
  - intros h itemsb G. destruct (review_ok _ _ _ _ _ _ _ G) as [items [Ga E]].
    exists items. split; [exact Ga|]. split; [rewrite E; symmetry; apply length_map|].
    intros i y N. rewrite E, on_items_nth in N.
    destruct (nth_error items i) as [x|] eqn:I; [|discriminate]. injection N as <-.
    exists x. cbn [ib_pid ib_kind ib_dec]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [|split; [|split]].
    + intro q. split; [apply dq_back|now intros ->].
    + intro w. exact (reason_of_a p pb e rv u h items i x Ga I w).
    + intros tr D.
      assert (nth_error itemsb i = Some (mkItemB (item_pid x) (item_kind x) (DTb tr))) as N
        by (rewrite E, on_items_nth, I; cbn [option_map]; now rewrite D).
      destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N)
        as (items' & ta & j & q & Ga' & I' & Et & _ & _ & _ & _ & V).
      rewrite Ga in Ga'. injection Ga' as <-. rewrite I in I'. injection I' as ->.
      exists ta. split; [reflexivity|]. split; [exact Et|exact (proj1 V)].
    + intros w D. apply (reason_of_review p pb e rv u h items i x Ga I w) in D.
      destruct D as (tr & _ & _ & D & _). now exists tr.
Qed.

(* ---------- PART for the unit ---------- *)
Theorem rows_about_the_unit_are_enough p pb e g g' u :
  (forall i tr cc, Releases (gate_a p e u) i tr cc -> Part g g' (rv_claim pb cc)) ->
  gate_b p pb e (Some g') u = gate_b p pb e (Some g) u.
Proof.
  intro P. unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review]. f_equal. unfold on_items. apply map_ext_in. intros x I. f_equal.
  destruct (item_dec x) as [q|tr|w] eqn:D; [reflexivity| |reflexivity].
  apply In_nth_error in I. destruct I as [i I].
  destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & J & B & _).
  assert (Releases (UnitOk h items) i tr (cc_of q tr)) as Rl by (now exists h, items, x, j, q).
  specialize (P i tr _ Rl). cbn [dec_b]. rewrite B.
  assert (st_b pb (env_policy e) (Some g') (cc_of q tr) (env_t e) =
    st_b pb (env_policy e) (Some g) (cc_of q tr) (env_t e)) as ->.
  { apply status_ref. apply (part_status _ _ _ _ _ _ _ P). apply st_b_status. }
  destruct (st_b pb (env_policy e) (Some g) (cc_of q tr) (env_t e)); [reflexivity|].
  do 2 f_equal. apply (end_unique pb (env_policy e) (Some g) (cc_of q tr) (env_t e) (tr_vu tr));
    [apply (part_ends _ _ _ _ _ _ P)|]; apply end_ok.
Qed.

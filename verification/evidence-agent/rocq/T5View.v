(* A1-r5 §13.3(f), T5 (W5): the view clauses (f0)–(f6) for any list of items
   with unique pids whose KT elements refer to earlier KQ elements (§13.3:
   without these premises (f0) is false). The pid clauses also need that a
   decision carries the pid of its element, and (f2), (f6) the T basis of (c).
   Derived from the §12.2 definitions only: no gate algorithm and no
   Admissible_a. T5Admissible.v discharges the premises for every output that
   Admissible_a accepts; TheoremsT5.v instantiates it with gate_a. *)
From Stdlib Require Import List Arith Bool Lia Permutation.
From Idris Require Import Types PolicyTypes W2Types InputSpec ViewSpec.
Import ListNotations.

(* The pid shown by a block; WB of UnitW shows none. *)
Definition block_pid (b : Block) : option PropId :=
  match b with
  | QB b => Some (qb_pid b)
  | TB b => Some (tb_pid b)
  | WB p _ _ => p
  | XB p _ => Some p
  end.

(* Clauses of §13.3(f) for ⟨Some h, G⟩ = V = view(U), U = UnitOk⟨h, items⟩.
   Each definition is the frozen text of one clause. *)

(* (f0) flat(V) is a permutation of ⟨blk(items[0]), …⟩; each element is shown by
   exactly one block, and that block is the image of its decision. *)
Definition T5_f0 (items : list Item) (V : View) : Prop :=
  Permutation (flat V) (map blk items) /\
  (forall i, In i items ->
    (forall q, item_dec i = DQ q -> blk i = QB (QB_of q)) /\
    (forall tr, item_dec i = DT tr ->
      blk i = TB (TB_of tr) /\ tb_label (TB_of tr) = lab (tr_st tr)) /\
    (forall w, item_dec i = DW w -> blk i = WB (Some (item_pid i)) (Some (item_kind i)) w)) /\
  (forall i, In i items -> exists k, nth_error (flat V) k = Some (blk i) /\
    forall k' b, nth_error (flat V) k' = Some b -> block_pid b = Some (item_pid i) -> k' = k).

(* (f1) The multiset of pids of all blocks of G equals that of the elements of U. *)
Definition T5_f1 (items : list Item) (V : View) : Prop :=
  Permutation (map block_pid (flat V)) (map (fun i => Some (item_pid i)) items).

(* (f2) A TB is never the head of a group; it stands in the tail of a group whose
   head is the block of the element τ.qref, and that head is a QB. *)
Definition T5_f2 (items : list Item) (V : View) : Prop :=
  (forall g tb, In g (snd V) -> head g <> TB tb) /\
  (forall tb, In (TB tb) (flat V) -> exists g, In g (snd V) /\ In (TB tb) (tail g)) /\
  (forall g tb, In g (snd V) -> In (TB tb) (tail g) ->
    exists i q, In i items /\ item_pid i = tb_qref tb /\ item_kind i = KQ /\
      item_dec i = DQ q /\ head g = blk i /\ head g = QB (QB_of q)).

(* (f3) Every QB has label FoundFragment and iso Block; every TB has iso Block
   and, in E0a, label MachineUnreviewed. *)
Definition T5_f3 (V : View) : Prop :=
  forall b, In b (flat V) ->
    (forall qb, b = QB qb -> qb_label qb = FoundFragment /\ qb_iso qb = IsoBlock) /\
    (forall tb, b = TB tb -> tb_iso tb = IsoBlock /\ tb_label tb = MachineUnreviewed).

(* (f4) QB.txt = q.txt of its element: a QB carries no other text. *)
Definition T5_f4 (items : list Item) (V : View) : Prop :=
  forall qb, In (QB qb) (flat V) ->
    exists i q, In i items /\ item_dec i = DQ q /\ blk i = QB qb /\ qb_txt qb = q_txt q.

(* (f5) The heads of the groups follow the order of the Q and X elements of U. *)
Definition T5_f5 (items : list Item) (V : View) : Prop :=
  map head (snd V) =
    map blk (filter (fun i => match item_kind i with KQ | KX _ => true | KT _ => false end)
      items).

(* (f6) For every t_d the header, the pid lists and the shape of the groups of
   VT t_d = view_t(U, t_d) equal those of V; the block of element i sits where
   blk(i) sits in V, and it is blk(i) if the element is withheld or t_d < vu,
   and XB⟨pid, κ⟩ otherwise; a T block never outlives its Q block. *)
Definition shape (V : View) : list (list (option PropId)) :=
  map (fun g => map block_pid (head g :: tail g)) (snd V).
Definition T5_f6 (items : list Item) (V : View) (VT : Time -> View) : Prop :=
  forall td,
    fst (VT td) = fst V /\ shape (VT td) = shape V /\
    (forall i, In i items -> exists k,
      nth_error (flat V) k = Some (blk i) /\
      (forall k' b, nth_error (flat (VT td)) k' = Some b ->
        block_pid b = Some (item_pid i) -> k' = k) /\
      (forall w, item_dec i = DW w -> nth_error (flat (VT td)) k = Some (blk i)) /\
      (forall q, item_dec i = DQ q ->
        (td < q_vu q -> nth_error (flat (VT td)) k = Some (blk i)) /\
        (q_vu q <= td ->
          nth_error (flat (VT td)) k = Some (XB (item_pid i) (item_kind i)))) /\
      (forall tr, item_dec i = DT tr ->
        (td < tr_vu tr -> nth_error (flat (VT td)) k = Some (blk i)) /\
        (tr_vu tr <= td ->
          nth_error (flat (VT td)) k = Some (XB (item_pid i) (item_kind i))))) /\
    (forall j tr, In j items -> item_dec j = DT tr ->
      exists i q, In i items /\ item_pid i = tr_qref tr /\ item_dec i = DQ q /\
        (td < tr_vu tr -> td < q_vu q)).

Definition T5_f (h : Header) (items : list Item) : Prop :=
  fst (view (UnitOk h items)) = Some h /\
  T5_f0 items (view (UnitOk h items)) /\ T5_f1 items (view (UnitOk h items)) /\
  T5_f2 items (view (UnitOk h items)) /\ T5_f3 (view (UnitOk h items)) /\
  T5_f4 items (view (UnitOk h items)) /\ T5_f5 items (view (UnitOk h items)) /\
  T5_f6 items (view (UnitOk h items)) (view_t (UnitOk h items)).

(* Premises on the item list. *)
Definition RefsEarlierQ (items : list Item) : Prop :=
  forall i p qr d, nth_error items i = Some (mkItem p (KT qr) d) ->
    exists j d', j < i /\ nth_error items j = Some (mkItem qr KQ d').
Definition DecPids (items : list Item) : Prop :=
  forall i, In i items ->
    (forall q, item_dec i = DQ q -> q_pid q = item_pid i) /\
    (forall tr, item_dec i = DT tr -> tr_pid tr = item_pid i).
Definition TBases (items : list Item) : Prop :=
  forall i id k tr, nth_error items i = Some (mkItem id k (DT tr)) ->
    k = KT (tr_qref tr) /\ exists j q, j < i /\
      nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\ tr_vu tr <= q_vu q.

(* List facts, independent of the §12.2 definitions. *)
Lemma perm_filter_split : forall (A : Type) (f : A -> bool) l,
  Permutation (filter f l ++ filter (fun x => negb (f x)) l) l.
Proof.
  intros A f l. induction l as [|x l IH]; [reflexivity|]. cbn.
  destruct (f x); cbn.
  - constructor. exact IH.
  - rewrite <- Permutation_middle. constructor. exact IH.
Qed.

Lemma perm_concat_heads : forall (A : Type) (T : A -> list A) H,
  Permutation (concat (map (fun i => i :: T i) H)) (H ++ concat (map T H)).
Proof.
  intros A T H. induction H as [|i H IH]; [reflexivity|]. cbn.
  constructor. rewrite IH. apply Permutation_app_swap_app.
Qed.

Lemma perm_filter_or : forall (A : Type) (f g : A -> bool) l,
  (forall x, In x l -> f x = true -> g x = false) ->
  Permutation (filter f l ++ filter g l) (filter (fun x => f x || g x) l).
Proof.
  intros A f g l. induction l as [|x l IH]; intro D; [reflexivity|]. cbn.
  assert (D' : forall y, In y l -> f y = true -> g y = false)
    by (intros y Y; apply D; right; exact Y).
  destruct (f x) eqn:F; cbn.
  - rewrite (D x (or_introl eq_refl) F). constructor. exact (IH D').
  - destruct (g x); cbn.
    + rewrite <- Permutation_middle. constructor. exact (IH D').
    + exact (IH D').
Qed.

Lemma filter_false : forall (A : Type) (l : list A), filter (fun _ => false) l = [].
Proof. intros A l. induction l; [reflexivity|exact IHl]. Qed.

Lemma perm_buckets : forall (A K : Type) (key : A -> K) (rf : K -> A -> bool) H L,
  NoDup (map key H) ->
  (forall k k' x, rf k x = true -> rf k' x = true -> k = k') ->
  Permutation (concat (map (fun i => filter (rf (key i)) L) H))
    (filter (fun x => existsb (fun i => rf (key i) x) H) L).
Proof.
  intros A K key rf H L N F. induction H as [|i H IH]; cbn.
  - rewrite filter_false. reflexivity.
  - inversion N as [|? ? NI N']; subst.
    rewrite (IH N'). apply perm_filter_or.
    intros x _ R. apply Bool.not_true_iff_false. intro E.
    apply existsb_exists in E. destruct E as (j & J & R').
    apply NI. rewrite (F _ _ _ R R'). apply in_map. exact J.
Qed.

Lemma NoDup_map_filter : forall (A K : Type) (key : A -> K) (f : A -> bool) l,
  NoDup (map key l) -> NoDup (map key (filter f l)).
Proof.
  intros A K key f l. induction l as [|x l IH]; intro N; cbn; [constructor|].
  inversion N as [|? ? NI N']; subst. destruct (f x); [cbn; constructor|exact (IH N')].
  - intro I. apply NI. apply in_map_iff in I. destruct I as (y & E & Y).
    apply filter_In in Y. rewrite <- E. apply in_map. exact (proj1 Y).
  - exact (IH N').
Qed.

Lemma NoDup_map_inj : forall (A K : Type) (key : A -> K) l x y,
  NoDup (map key l) -> In x l -> In y l -> key x = key y -> x = y.
Proof.
  intros A K key l. induction l as [|z l IH]; intros x y N X Y E; [contradiction|].
  inversion N as [|? ? NI N']; subst.
  destruct X as [<-|X]; destruct Y as [<-|Y]; try reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Y.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact X.
  - exact (IH x y N' X Y E).
Qed.

(* Each non-head element belongs to exactly one bucket of a head; heads belong to
   none. Then heads with their buckets rearrange the list. *)
Lemma arrangement_perm : forall (hd : Item -> bool) (rf : PropId -> Item -> bool) items,
  NoDup (map item_pid items) ->
  (forall p p' x, rf p x = true -> rf p' x = true -> p = p') ->
  (forall x, In x items -> hd x = true -> forall p, rf p x = false) ->
  (forall x, In x items -> hd x = false ->
    exists i, In i items /\ hd i = true /\ rf (item_pid i) x = true) ->
  Permutation (concat (map (fun i => i :: filter (rf (item_pid i)) items) (filter hd items)))
    items.
Proof.
  intros hd rf items N F HN NH.
  rewrite perm_concat_heads.
  rewrite (perm_buckets _ _ item_pid rf _ items (NoDup_map_filter _ _ _ _ _ N) F).
  rewrite <- (perm_filter_split _ hd items) at 3.
  apply Permutation_app_head.
  apply Permutation_refl'. apply filter_ext_in.
  intros x X. cbn beta. destruct (hd x) eqn:Hx; cbn.
  - apply Bool.not_true_iff_false. intro E.
    apply existsb_exists in E. destruct E as (i & _ & R).
    rewrite (HN x X Hx) in R. discriminate R.
  - destruct (NH x X Hx) as (i & I & Hi & R).
    apply existsb_exists. exists i. split; [apply filter_In; exact (conj I Hi)|exact R].
Qed.

Lemma nth_error_map_some : forall (A B : Type) (f : A -> B) l k x,
  nth_error l k = Some x -> nth_error (map f l) k = Some (f x).
Proof. intros A B f l k x E. rewrite nth_error_map, E. reflexivity. Qed.

(* Unique keys of a list give a unique position for each key. *)
Lemma unique_position : forall (A K : Type) (key : A -> K) l k k' x y,
  NoDup (map key l) -> nth_error l k = Some x -> nth_error l k' = Some y ->
  key y = key x -> k' = k.
Proof.
  intros A K key l k k' x y N X Y E.
  apply (proj1 (NoDup_nth_error (map key l)) N k' k).
  - apply nth_error_Some. rewrite nth_error_map, Y. discriminate.
  - rewrite !nth_error_map, X, Y. cbn. rewrite E. reflexivity.
Qed.

Lemma refs_in : forall items, RefsEarlierQ items ->
  forall x qr, In x items -> item_kind x = KT qr ->
  exists d, In (mkItem qr KQ d) items.
Proof.
  intros items R x qr X K. apply In_nth_error in X. destruct X as (n & X).
  destruct x as [p k d]. cbn in K. subst k.
  destruct (R n p qr d X) as (j & d' & _ & J).
  exists d'. exact (nth_error_In _ _ J).
Qed.

(* (f0). Mutants of view, of is_head and refers_to and of the premises are
   rejected here (reviews/w5/reproduce.sh). *)
Theorem T5_f0_list : forall h items, NoDup (map item_pid items) -> RefsEarlierQ items ->
  DecPids items -> T5_f0 items (view (UnitOk h items)).
Proof.
  intros h items N R D.
  set (arr := concat (map (fun i => i :: filter (refers_to (item_pid i)) items)
    (filter is_head items))).
  assert (FL : flat (view (UnitOk h items)) = map blk arr).
  { unfold flat, view, view_with, arr. cbn [snd]. rewrite concat_map, !map_map.
    cbn [head tail map]. reflexivity. }
  assert (P : Permutation arr items).
  { apply arrangement_perm; [exact N| | |].
    - intros p p' x. unfold refers_to. destruct (item_kind x) as [|qr|]; try discriminate.
      destruct (id_eq_dec qr p), (id_eq_dec qr p'); try discriminate. congruence.
    - intros x _ Hx p. unfold is_head in Hx. unfold refers_to.
      destruct (item_kind x); [reflexivity|discriminate Hx|reflexivity].
    - intros x X Hx. unfold is_head in Hx.
      destruct (item_kind x) as [|qr|] eqn:K; try discriminate Hx.
      destruct (refs_in items R x qr X K) as (d & I).
      exists (mkItem qr KQ d). split; [exact I|]. split; [reflexivity|].
      unfold refers_to. rewrite K. cbn. destruct (id_eq_dec qr qr); congruence. }
  assert (BP : forall i, In i items -> block_pid (blk i) = Some (item_pid i)).
  { intros i I. destruct (D i I) as (DQp & DTp). unfold blk.
    destruct (item_dec i) as [q|tr|w] eqn:E; cbn.
    - rewrite (DQp q eq_refl). reflexivity.
    - rewrite (DTp tr eq_refl). reflexivity.
    - reflexivity. }
  assert (PF : Permutation (flat (view (UnitOk h items))) (map blk items))
    by (rewrite FL; apply Permutation_map; exact P).
  split; [exact PF|]. split.
  - intros i _. unfold blk. split; [|split].
    + intros q E. rewrite E. reflexivity.
    + intros tr E. rewrite E. split; reflexivity.
    + intros w E. rewrite E. reflexivity.
  - intros i I.
    assert (IA : In i arr) by (apply (Permutation_in _ (Permutation_sym P)); exact I).
    apply In_nth_error in IA. destruct IA as (k & K).
    exists k. rewrite FL. split; [exact (nth_error_map_some _ _ blk _ _ _ K)|].
    intros k' b B E. rewrite nth_error_map in B.
    destruct (nth_error arr k') as [y|] eqn:Y; [|discriminate B]. injection B as B.
    assert (YI : In y items)
      by (apply (Permutation_in _ P); exact (nth_error_In _ _ Y)).
    assert (NA : NoDup (map item_pid arr))
      by (apply (Permutation_NoDup (Permutation_map item_pid (Permutation_sym P))); exact N).
    apply (unique_position _ _ item_pid arr k k' i y NA K Y).
    rewrite <- B, (BP y YI) in E. injection E as E. exact E.
Qed.

(* The flat list of any view_with is the image of one arrangement of items. *)
Definition arrangement (items : list Item) : list Item :=
  concat (map (fun i => i :: filter (refers_to (item_pid i)) items) (filter is_head items)).

Lemma flat_view_with : forall b h items,
  flat (view_with b (UnitOk h items)) = map b (arrangement items).
Proof.
  intros b h items. unfold flat, view_with, arrangement. cbn [snd].
  rewrite concat_map, !map_map. reflexivity.
Qed.

Lemma arrangement_in : forall items x, In x (arrangement items) -> In x items.
Proof.
  intros items x X. unfold arrangement in X. apply in_concat in X.
  destruct X as (l & L & X). apply in_map_iff in L. destruct L as (i & <- & I).
  apply filter_In in I. destruct X as [<-|X]; [exact (proj1 I)|].
  apply filter_In in X. exact (proj1 X).
Qed.

Lemma arrangement_perm_items : forall items,
  NoDup (map item_pid items) -> RefsEarlierQ items -> Permutation (arrangement items) items.
Proof.
  intros items N R. apply arrangement_perm; [exact N| | |].
  - intros p p' x. unfold refers_to. destruct (item_kind x) as [|qr|]; try discriminate.
    destruct (id_eq_dec qr p), (id_eq_dec qr p'); try discriminate. congruence.
  - intros x _ Hx p. unfold is_head in Hx. unfold refers_to.
    destruct (item_kind x); [reflexivity|discriminate Hx|reflexivity].
  - intros x X Hx. unfold is_head in Hx.
    destruct (item_kind x) as [|qr|] eqn:K; try discriminate Hx.
    destruct (refs_in items R x qr X K) as (d & I).
    exists (mkItem qr KQ d). split; [exact I|]. split; [reflexivity|].
    unfold refers_to. rewrite K. cbn. destruct (id_eq_dec qr qr); congruence.
Qed.

Lemma block_pid_blk : forall items i, DecPids items -> In i items ->
  block_pid (blk i) = Some (item_pid i).
Proof.
  intros items i D I. destruct (D i I) as (DQp & DTp). unfold blk.
  destruct (item_dec i) as [q|tr|w] eqn:E; cbn.
  - rewrite (DQp q eq_refl). reflexivity.
  - rewrite (DTp tr eq_refl). reflexivity.
  - reflexivity.
Qed.

(* (f1) from (f0). *)
Theorem T5_f1_list : forall h items,
  NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items ->
  T5_f1 items (view (UnitOk h items)).
Proof.
  intros h items N R D. destruct (T5_f0_list h items N R D) as (P & _).
  unfold T5_f1. rewrite (Permutation_map block_pid P), map_map.
  apply Permutation_refl'. apply map_ext_in. intros i I. exact (block_pid_blk items i D I).
Qed.

Lemma view_group_in : forall b h items g,
  In g (snd (view_with b (UnitOk h items))) ->
  exists i, In i items /\ is_head i = true /\
    g = mkGroup (b i) (map b (filter (refers_to (item_pid i)) items)).
Proof.
  intros b h items g G. cbn [view_with snd] in G. apply in_map_iff in G.
  destruct G as (i & <- & I). apply filter_In in I. exists i. exact (conj (proj1 I) (conj (proj2 I) eq_refl)).
Qed.

Lemma in_flat : forall V b, In b (flat V) -> exists g, In g (snd V) /\ In b (head g :: tail g).
Proof.
  intros V b B. unfold flat in B. apply in_concat in B. destruct B as (l & L & B).
  apply in_map_iff in L. destruct L as (g & <- & G). exists g. exact (conj G B).
Qed.

(* (f2) from the T basis of (c) and unique pids. *)
Theorem T5_f2_list : forall h items,
  NoDup (map item_pid items) -> TBases items -> T5_f2 items (view (UnitOk h items)).
Proof.
  intros h items N T.
  assert (NH : forall g tb, In g (snd (view (UnitOk h items))) -> head g <> TB tb).
  { intros g tb G E. destruct (view_group_in blk h items g G) as (i & I & Hi & ->).
    cbn [head] in E. unfold blk in E. destruct i as [id k d]. cbn in E, Hi.
    destruct d as [q|tr|w]; try discriminate E.
    apply In_nth_error in I. destruct I as (n & I).
    destruct (T n id k tr I) as (K & _). subst k. discriminate Hi. }
  split; [exact NH|]. split.
  - intros tb B. destruct (in_flat _ _ B) as (g & G & [E|E]).
    + exfalso. exact (NH g tb G E).
    + exists g. exact (conj G E).
  - intros g tb G B. destruct (view_group_in blk h items g G) as (i & I & Hi & ->).
    cbn [head tail] in B |- *. apply in_map_iff in B. destruct B as (j & B & J).
    apply filter_In in J. destruct J as (J & Rj).
    destruct j as [jd jk jdec]. unfold blk in B. cbn in B, Rj.
    destruct jdec as [q|tr|w]; try discriminate B. injection B as <-.
    apply In_nth_error in J. destruct J as (n & J).
    destruct (T n jd jk tr J) as (K & m & q & _ & M & _). subst jk.
    unfold refers_to in Rj. cbn in Rj.
    destruct (id_eq_dec (tr_qref tr) (item_pid i)) as [E|]; [|discriminate Rj].
    assert (Ei : i = mkItem (tr_qref tr) KQ (DQ q)).
    { apply (NoDup_map_inj _ _ item_pid items); [exact N|exact I| |exact (eq_sym E)].
      exact (nth_error_In _ _ M). }
    subst i. exists (mkItem (tr_qref tr) KQ (DQ q)), q.
    split; [exact (nth_error_In _ _ M)|]. repeat split.
Qed.

(* (f3) from the definitions of QB, TB and lab; every block of view is a blk. *)
Theorem T5_f3_list : forall h items, T5_f3 (view (UnitOk h items)).
Proof.
  intros h items b B. unfold view in B. rewrite flat_view_with in B.
  apply in_map_iff in B. destruct B as (i & <- & _). unfold blk.
  destruct (item_dec i) as [q|tr|w]; split; intros x E; try discriminate E.
  - injection E as <-. cbn. destruct q; split; reflexivity.
  - injection E as <-. cbn. split; [reflexivity|]. destruct (tr_st tr). reflexivity.
Qed.

(* (f4) from the definition of QB. *)
Theorem T5_f4_list : forall h items, T5_f4 items (view (UnitOk h items)).
Proof.
  intros h items qb B. unfold view in B. rewrite flat_view_with in B.
  apply in_map_iff in B. destruct B as (i & B & I).
  exists i. unfold blk in B |- *.
  destruct (item_dec i) as [q|tr|w] eqn:E; try discriminate B.
  injection B as <-. exists q. split; [exact (arrangement_in _ _ I)|].
  split; [reflexivity|]. split; reflexivity.
Qed.

(* (f5) from the construction of view. *)
Theorem T5_f5_list : forall h items, T5_f5 items (view (UnitOk h items)).
Proof.
  intros h items. unfold T5_f5, view, view_with. cbn [snd]. rewrite map_map. cbn [head].
  reflexivity.
Qed.

(* (f6) from the definition of view_t and the T basis of (c). *)
Theorem T5_f6_list : forall h items,
  NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items -> TBases items ->
  T5_f6 items (view (UnitOk h items)) (view_t (UnitOk h items)).
Proof.
  intros h items N R D T td.
  assert (P := arrangement_perm_items items N R).
  assert (BT : forall i, In i items -> block_pid (blk_t td i) = Some (item_pid i)).
  { intros i I. pose proof (block_pid_blk items i D I) as E. unfold blk_t.
    destruct (blk i) as [b|b|p k w|p k]; cbn in E |- *.
    - destruct (qb_vu b <=? td); cbn; congruence.
    - destruct (tb_vu b <=? td); cbn; congruence.
    - exact E.
    - exact E. }
  assert (FT : flat (view_t (UnitOk h items) td) = map (blk_t td) (arrangement items))
    by (unfold view_t; apply flat_view_with).
  assert (FV : flat (view (UnitOk h items)) = map blk (arrangement items))
    by (unfold view; apply flat_view_with).
  split; [reflexivity|]. split.
  - unfold shape, view_t, view, view_with. cbn [snd]. rewrite !map_map.
    apply map_ext_in. intros i I. apply filter_In in I. destruct I as (I & _).
    cbn [head tail map]. rewrite (BT i I), (block_pid_blk items i D I). f_equal.
    rewrite !map_map. apply map_ext_in. intros j J. apply filter_In in J.
    rewrite (BT j (proj1 J)), (block_pid_blk items j D (proj1 J)). reflexivity.
  - split.
    + intros i I.
      assert (IA : In i (arrangement items))
        by (apply (Permutation_in _ (Permutation_sym P)); exact I).
      apply In_nth_error in IA. destruct IA as (k & K).
      exists k. rewrite FV, FT. split; [exact (nth_error_map_some _ _ blk _ _ _ K)|].
      rewrite (nth_error_map_some _ _ (blk_t td) _ _ _ K). split.
      * intros k' b B E. rewrite nth_error_map in B.
        destruct (nth_error (arrangement items) k') as [y|] eqn:Y; [|discriminate B].
        injection B as B.
        assert (YI : In y items)
          by (apply (Permutation_in _ P); exact (nth_error_In _ _ Y)).
        assert (NA : NoDup (map item_pid (arrangement items)))
          by (apply (Permutation_NoDup (Permutation_map item_pid (Permutation_sym P))); exact N).
        apply (unique_position _ _ item_pid _ k k' i y NA K Y).
        rewrite <- B, (BT y YI) in E. injection E as E. exact E.
      * unfold blk_t, blk.
        split; [|split].
        -- intros w E. rewrite E. reflexivity.
        -- intros q E. rewrite E. cbn [qb_vu QB_of].
           split; intro L; f_equal; [rewrite (proj2 (Nat.leb_gt _ _) L)|
             rewrite (proj2 (Nat.leb_le _ _) L)]; reflexivity.
        -- intros tr E. rewrite E. cbn [tb_vu TB_of].
           split; intro L; f_equal; [rewrite (proj2 (Nat.leb_gt _ _) L)|
             rewrite (proj2 (Nat.leb_le _ _) L)]; reflexivity.
    + intros j tr J E. apply In_nth_error in J. destruct J as (n & J).
      destruct j as [jd jk jdec]. cbn in E. subst jdec.
      destruct (T n jd jk tr J) as (_ & m & q & _ & M & L).
      exists (mkItem (tr_qref tr) KQ (DQ q)), q.
      split; [exact (nth_error_In _ _ M)|]. split; [reflexivity|]. split; [reflexivity|].
      lia.
Qed.

(* All of §13.3(f) for such a list. *)
Theorem T5_f_list : forall h items,
  NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items -> TBases items ->
  T5_f h items.
Proof.
  intros h items N R D T.
  split; [reflexivity|].
  split; [exact (T5_f0_list h items N R D)|].
  split; [exact (T5_f1_list h items N R D)|].
  split; [exact (T5_f2_list h items N T)|].
  split; [exact (T5_f3_list h items)|].
  split; [exact (T5_f4_list h items)|].
  split; [exact (T5_f5_list h items)|].
  exact (T5_f6_list h items N R D T).
Qed.

(* Independent W5 definitions review (A1-r5 §12.2), candidate dedda07.
   Built on top of the candidate library in a temporary directory; changes
   nothing in the candidate. Checks:
   1. inl_of computes and agrees with inline_safe on boundary cases (§4.3);
   2. a literal, recursion-based reading of view(UnitOk) from §12.2 equals
      the candidate view_with (no lost, extra or reordered groups/blocks);
   3. view_t is view(U) with only QB/TB blocks of vu ≤ t_d replaced by XB of
      their own element, WB kept, group shape kept;
   4. a concrete unit: Q, T on Q, withheld T on Q, X, T on X; view, flat, view_t. *)
From Stdlib Require Import List Arith Bool ZArith Lia Permutation.
From Idris Require Import Types PolicyTypes W2Types BoundarySpec InputSpec ViewSpec.
Import ListNotations.

(* 1. inl. *)
Example inl_plain : inl_of [97; 98] = true. Proof. vm_compute. reflexivity. Qed.
Example inl_empty : inl_of [] = true. Proof. vm_compute. reflexivity. Qed.
Example inl_LF : inl_of [97; 10] = false. Proof. vm_compute. reflexivity. Qed.
Example inl_PS : inl_of [8233] = false. Proof. vm_compute. reflexivity. Qed.
Example inl_balanced : inl_of [8294; 97; 8297] = true. Proof. vm_compute. reflexivity. Qed.
Example inl_open : inl_of [8294; 97] = false. Proof. vm_compute. reflexivity. Qed.
Example inl_neg_prefix : inl_of [8297; 8294] = false. Proof. vm_compute. reflexivity. Qed.
Example inl_FSI_nested : inl_of [8296; 8295; 8297; 8297] = true. Proof. vm_compute. reflexivity. Qed.
(* LRE/PDF (U+202A..U+202E) are not counted by δ: inline_safe ignores them. *)
Example inl_embedding : inl_of [8234] = true. Proof. vm_compute. reflexivity. Qed.

Lemma independent_inl_neg_prefix : ~ inline_safe [8297; 8294].
Proof.
  intros [[P _] _]. specialize (P [8297] (ex_intro _ [8294] eq_refl)).
  vm_compute in P. apply P. reflexivity.
Qed.

(* 2. Literal reading of §12.2 view by structural recursion. *)
Definition tail_lit (p : PropId) (items : list Item) : list Block :=
  flat_map (fun j => match item_kind j with
                     | KT qr => if id_eq_dec qr p then [blk j] else []
                     | _ => [] end) items.
Definition groups_gen (all items : list Item) : list Group :=
  flat_map (fun i => match item_kind i with
                     | KQ | KX _ => [mkGroup (blk i) (tail_lit (item_pid i) all)]
                     | KT _ => [] end) items.
Definition groups_lit (items : list Item) : list Group := groups_gen items items.
Definition view_lit (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items => (Some h, groups_lit items)
  end.

Lemma tail_lit_eq : forall p items,
  tail_lit p items = map blk (filter (refers_to p) items).
Proof.
  intros p items. unfold tail_lit. induction items as [|j js IH]; [reflexivity|].
  cbn [flat_map filter]. unfold refers_to at 1.
  destruct (item_kind j) as [|qr|g]; cbn [app]; try exact IH.
  destruct (id_eq_dec qr p); cbn [app map]; rewrite IH; reflexivity.
Qed.

Lemma groups_gen_eq : forall all items,
  map (fun i => mkGroup (blk i) (map blk (filter (refers_to (item_pid i)) all)))
      (filter is_head items) = groups_gen all items.
Proof.
  intros all items. unfold groups_gen. induction items as [|i is IH]; [reflexivity|].
  cbn [filter flat_map]. unfold is_head at 1.
  destruct (item_kind i); cbn [map app]; rewrite ?IH, ?tail_lit_eq; reflexivity.
Qed.

Lemma independent_view_literal : forall U, view U = view_lit U.
Proof.
  intros [h items|w]; [|reflexivity]. cbn [view view_with view_lit]. f_equal.
  apply groups_gen_eq.
Qed.

Lemma independent_flat_unitW : forall w, flat (view (UnitW w)) = [WB None None w].
Proof. reflexivity. Qed.

(* 3. view_t is view with only expired QB/TB replaced by XB of the own element. *)
Definition repl (td : Time) (i : Item) (b b' : Block) : Prop :=
  match b with
  | QB qb => if qb_vu qb <=? td then b' = XB (item_pid i) (item_kind i) else b' = b
  | TB tb => if tb_vu tb <=? td then b' = XB (item_pid i) (item_kind i) else b' = b
  | WB _ _ _ | XB _ _ => b' = b
  end.

Lemma independent_blk_t_repl : forall td i, repl td i (blk i) (blk_t td i).
Proof.
  intros td i. unfold blk_t, repl.
  destruct (blk i) as [qb|tb|? ? ?|? ?]; try reflexivity.
  - destruct (qb_vu qb <=? td); reflexivity.
  - destruct (tb_vu tb <=? td); reflexivity.
Qed.

Lemma independent_view_t_shape : forall h items td,
  view_t (UnitOk h items) td =
  (Some h, map (fun g => mkGroup (fst g) (snd g))
     (map (fun i => (blk_t td i, map (blk_t td) (filter (refers_to (item_pid i)) items)))
          (filter is_head items))).
Proof. intros. cbn. rewrite map_map. reflexivity. Qed.

Lemma independent_view_t_unitW : forall w td, view_t (UnitW w) td = view (UnitW w).
Proof. reflexivity. Qed.

(* Pointwise: groups of view and view_t correspond, each block via repl. *)
Lemma independent_view_t_pointwise : forall h items td,
  Forall2 (fun g g' => repl td (fst g) (head (snd g)) (head g') /\
                       Forall2 (fun j_b b' => repl td (fst j_b) (snd j_b) b')
                               (map (fun j => (j, blk j)) (filter (refers_to (item_pid (fst g))) items))
                               (tail g'))
          (map (fun i => (i, mkGroup (blk i) (map blk (filter (refers_to (item_pid i)) items))))
               (filter is_head items))
          (snd (view_t (UnitOk h items) td)).
Proof.
  intros h items td. cbn [view_t view_with snd].
  induction (filter is_head items) as [|i is IH]; cbn [map]; constructor; [|exact IH].
  split; [apply independent_blk_t_repl|]. cbn [fst snd head tail].
  induction (filter (refers_to (item_pid i)) items) as [|j js IHj]; cbn [map]; constructor;
    [apply independent_blk_t_repl|exact IHj].
Qed.

(* 4. Concrete unit. *)
Definition p1 : PropId := mkId 1.
Definition p2 : PropId := mkId 2.
Definition p3 : PropId := mkId 3.
Definition p4 : PropId := mkId 4.
Definition p5 : PropId := mkId 5.
Definition q1 : QuoteOut :=
  mkQuote p1 [97] (mkId 9) 0 1 (mkId 7) (mkId 8) (mkId 6) 10 (mkId 0) (mkId 0) NoClaim 50.
Definition t2 : TransOut :=
  mkTrans p2 p1 (mkId 7) 10 1 (mkId 3) [mkSeg 0 1 [98]] Unreviewed (mkId 4)
    (mkId 5) (mkId 6) None 30.
Definition its : list Item :=
  [ mkItem p1 KQ (DQ q1); mkItem p2 (KT p1) (DT t2); mkItem p3 (KT p1) (DW missing_record);
    mkItem p4 (KX 7) (DW unsupported_type); mkItem p5 (KT p4) (DW missing_basis) ].
Definition hd0 : Header := mkHeader (mkId 1) (mkId 0) (mkId 0)
  (mkContext (mkId 0) (mkId 0) (mkId 0) (mkId 0) None) 5.
Definition U0 : Unit := UnitOk hd0 its.

Example ex_view : view U0 =
  (Some hd0,
   [ mkGroup (QB (mkQBlock p1 [97] (mkId 7) (mkId 8) (mkId 6) 10 1 NoClaim 50 FoundFragment IsoBlock true))
             [ TB (mkTBlock p2 p1 (mkId 3) [mkSeg 0 1 [98]] MachineUnreviewed (mkId 5) (mkId 6) None 30 IsoBlock);
               WB (Some p3) (Some (KT p1)) missing_record ];
     mkGroup (WB (Some p4) (Some (KX 7)) unsupported_type)
             [ WB (Some p5) (Some (KT p4)) missing_basis ] ]).
Proof. reflexivity. Qed.

Example ex_flat_perm : Permutation (flat (view U0)) (map blk its).
Proof. vm_compute. apply Permutation_refl. Qed.

(* td = 30: TB expired (30 ≤ 30), QB alive (30 < 50). *)
Example ex_view_t_30 : map (fun g => head g :: tail g) (snd (view_t U0 30)) =
  [ [ blk (nth 0 its (mkItem p1 KQ (DW missing_entry)));
      XB p2 (KT p1); WB (Some p3) (Some (KT p1)) missing_record ];
    [ WB (Some p4) (Some (KX 7)) unsupported_type; WB (Some p5) (Some (KT p4)) missing_basis ] ].
Proof. reflexivity. Qed.
Example ex_view_t_29 : view_t U0 29 = view U0. Proof. reflexivity. Qed.
Example ex_view_t_50 : map (fun g => head g :: tail g) (snd (view_t U0 50)) =
  [ [ XB p1 KQ; XB p2 (KT p1); WB (Some p3) (Some (KT p1)) missing_record ];
    [ WB (Some p4) (Some (KX 7)) unsupported_type; WB (Some p5) (Some (KT p4)) missing_basis ] ].
Proof. reflexivity. Qed.

(* Duplicate pids (excluded by WF_unit): the T block appears once per matching
   head, so (f0) genuinely needs NoDup. *)
Definition its_dup : list Item :=
  [ mkItem p1 KQ (DQ q1); mkItem p1 KQ (DQ q1); mkItem p2 (KT p1) (DT t2) ].
Example ex_dup_breaks_perm :
  length (flat (view (UnitOk hd0 its_dup))) = 4 /\ length (map blk its_dup) = 3.
Proof. split; reflexivity. Qed.
(* T on a later Q (forbidden by EarlierQ) is still shown under that Q by
   view: (f0) itself does not need "earlier", only "refers to some head". *)
Definition its_late : list Item := [ mkItem p2 (KT p1) (DT t2); mkItem p1 KQ (DQ q1) ].
Example ex_late_ok : Permutation (flat (view (UnitOk hd0 its_late))) (map blk its_late).
Proof. vm_compute. apply perm_swap. Qed.
(* T on a missing head is dropped by view. *)
Definition its_orphan : list Item := [ mkItem p2 (KT p1) (DT t2) ].
Example ex_orphan_dropped : flat (view (UnitOk hd0 its_orphan)) = [].
Proof. reflexivity. Qed.

Print Assumptions independent_view_literal.
Print Assumptions independent_view_t_pointwise.
Print Assumptions independent_inl_neg_prefix.
Print Assumptions ex_view.
Print Assumptions ex_flat_perm.
Print Assumptions ex_view_t_30.

(* 5. Agreement with the accepted W1 algorithm (outside the spec layer; the
   candidate announces this lemma for the theorem module). *)
From Idris Require Import BoundaryAlg BoundaryRefl.
Lemma independent_inl_of_alg : forall x, inl_of x = inline_safeb x.
Proof.
  intro x. destruct (inl_of x) eqn:A, (inline_safeb x) eqn:B; try reflexivity.
  - apply inl_of_spec in A. apply inline_safeb_ref in A. congruence.
  - apply inline_safeb_ref in B. apply inl_of_spec in B. congruence.
Qed.
Print Assumptions independent_inl_of_alg.

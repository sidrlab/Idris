(* Independent final review of W5, candidate 798199e37966dcab75013a296ed066f0f2599f58.
   Compiled on top of the candidate library, outside the repository. Checks:
   R1  T5_b is exactly the conclusion of the accepted T1' (W4), derived from
       TheoremsA.T1' without T5_admissible.
   R2  (f2) is not a consequence of (f0), (f1), (f5): a view that keeps every
       block but puts a TB under the wrong QB satisfies T5_f0, T5_f1, T5_f5
       and falsifies T5_f2. No candidate mutant targets (f2).
   R3  (f5) is not a consequence of (f0), (f2): reversed group order keeps
       T5_f0, T5_f2 and falsifies T5_f5. No candidate mutant targets (f5).
   R4  The sentence of (f6) "a T block never outlives its Q block" in view_t
       terms: in every gate_a run and at every t_d, a TB shown in view_t has
       its QB shown in view_t as well, with t_d < vu. *)
From Stdlib Require Import List Arith Lia Permutation.
From Idris Require Import Types PolicyTypes W2Types InputSpec AdmissibleA GateA GateASound
  ExamplesA ExamplesW4 TheoremsA ViewSpec T5View T5Admissible TheoremsT5 ExamplesW5.
Import ListNotations.

(* R1. *)
Lemma independent_T5_b_from_T1' : forall p env u h items,
  gate_a p env u = UnitOk h items -> T5_b p env u h items.
Proof.
  intros p env u h items G i id k d N (q & ->). exists q. split; [reflexivity|].
  exact (T1' p env u h items i id k q G N).
Qed.

(* Two Q elements and a T on the second one. *)
Definition qx := mkQuote xid source (eid entry) 0 4 test_rev (eobj entry) (orig entry)
  3 (mkId 5) (mkId 2) NoClaim 28.
Definition I0 := mkItem xid KQ (DQ qx).
Definition I1 := mkItem qid KQ (DQ q0).
Definition I2 := mkItem tid (KT qid) (DT t0).
Definition items2 := [I0; I1; I2].

Lemma items2_premises :
  NoDup (map item_pid items2) /\ RefsEarlierQ items2 /\ DecPids items2 /\ TBases items2.
Proof.
  split; [|split; [|split]].
  - vm_compute. repeat constructor; cbn; intuition discriminate.
  - intros i p qr d E. destruct i as [|[|[|i]]]; cbn in E; try discriminate E.
    + injection E as <- <- <-. exists 1, (DQ q0). split; [lia|reflexivity].
    + destruct i; discriminate E.
  - intros i [<-|[<-|[<-|[]]]]; split; intros x E; cbn in E; try discriminate E;
      injection E as <-; reflexivity.
  - intros i id k tr E. destruct i as [|[|[|i]]]; cbn in E; try discriminate E.
    + injection E as <- <- <-. split; [reflexivity|].
      exists 1, q0. split; [lia|]. split; [reflexivity|]. vm_compute. lia.
    + destruct i; discriminate E.
Qed.

Lemma images_of_blk : forall items (V : View),
  forall i, In i items ->
    (forall q, item_dec i = DQ q -> blk i = QB (QB_of q)) /\
    (forall tr, item_dec i = DT tr ->
      blk i = TB (TB_of tr) /\ tb_label (TB_of tr) = lab (tr_st tr)) /\
    (forall w, item_dec i = DW w -> blk i = WB (Some (item_pid i)) (Some (item_kind i)) w).
Proof.
  intros items V i _. unfold blk. split; [|split].
  - intros q E. rewrite E. reflexivity.
  - intros tr E. rewrite E. split; reflexivity.
  - intros w E. rewrite E. reflexivity.
Qed.

Ltac unique_positions :=
  intros k' b B E; destruct k' as [|[|[|k']]]; vm_compute in B;
  first [ discriminate B | destruct k'; discriminate B
        | injection B as <-; vm_compute in E; first [reflexivity | injection E as E; lia] ].

(* R2. TB of I2 under the head of I0 instead of I1. *)
Definition V_mis : View :=
  (Some header0, [mkGroup (blk I0) [blk I2]; mkGroup (blk I1) []]).

Lemma independent_mis_f0 : T5_f0 items2 V_mis.
Proof.
  split; [|split; [exact (images_of_blk items2 V_mis)|]].
  - cbv [flat V_mis items2 snd map concat app head tail].
    apply perm_skip. apply perm_swap.
  - intros i [<-|[<-|[<-|[]]]].
    + exists 0. split; [vm_compute; reflexivity|]. unique_positions.
    + exists 2. split; [vm_compute; reflexivity|]. unique_positions.
    + exists 1. split; [vm_compute; reflexivity|]. unique_positions.
Qed.

Lemma independent_mis_f1 : T5_f1 items2 V_mis.
Proof.
  unfold T5_f1. cbv [flat V_mis items2 snd map concat app head tail].
  apply perm_skip. apply perm_swap.
Qed.

Lemma independent_mis_f5 : T5_f5 items2 V_mis.
Proof. vm_compute. reflexivity. Qed.

Lemma independent_mis_not_f2 : ~ T5_f2 items2 V_mis.
Proof.
  intros (_ & _ & H).
  destruct (H (mkGroup (blk I0) [blk I2]) (TB_of t0)) as (i & q & I & P & _ & _ & E & _);
    [left; reflexivity|vm_compute; left; reflexivity|].
  destruct I as [<-|[<-|[<-|[]]]]; vm_compute in P; try (injection P as P; lia).
  vm_compute in E. discriminate E.
Qed.

(* The true view of items2 differs from V_mis, and the candidate proves T5_f2 for it. *)
Example independent_view_items2 :
  view (UnitOk header0 items2) = (Some header0, [mkGroup (blk I0) []; mkGroup (blk I1) [blk I2]]).
Proof. vm_compute. reflexivity. Qed.

(* R3. Groups in reverse order. *)
Definition V_rev : View :=
  (Some header0, [mkGroup (blk I1) [blk I2]; mkGroup (blk I0) []]).

Lemma independent_rev_f0 : T5_f0 items2 V_rev.
Proof.
  split; [|split; [exact (images_of_blk items2 V_rev)|]].
  - cbv [flat V_rev items2 snd map concat app head tail].
    apply Permutation_sym. exact (Permutation_cons_append [blk I1; blk I2] (blk I0)).
  - intros i [<-|[<-|[<-|[]]]].
    + exists 2. split; [vm_compute; reflexivity|]. unique_positions.
    + exists 0. split; [vm_compute; reflexivity|]. unique_positions.
    + exists 1. split; [vm_compute; reflexivity|]. unique_positions.
Qed.

Lemma independent_rev_f2 : T5_f2 items2 V_rev.
Proof.
  split; [|split].
  - intros g tb [<-|[<-|[]]]; vm_compute; discriminate.
  - intros tb B. vm_compute in B. destruct B as [B|[B|[B|[]]]]; try discriminate B.
    exists (mkGroup (blk I1) [blk I2]). split; [left; reflexivity|].
    rewrite <- B. left. reflexivity.
  - intros g tb [<-|[<-|[]]] B; cbn [tail] in B; [|contradiction].
    destruct B as [B|[]]. vm_compute in B. injection B as <-.
    exists I1, q0. split; [right; left; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; reflexivity.
Qed.

Lemma independent_rev_not_f5 : ~ T5_f5 items2 V_rev.
Proof. unfold T5_f5. vm_compute. discriminate. Qed.

(* R4. *)
Lemma independent_tb_shown_has_qb_shown : forall p env u h items td tb,
  gate_a p env u = UnitOk h items ->
  In (TB tb) (flat (view_t (UnitOk h items) td)) ->
  exists qb, In (QB qb) (flat (view_t (UnitOk h items) td)) /\
    qb_pid qb = tb_qref tb /\ td < qb_vu qb /\ td < tb_vu tb.
Proof.
  intros p env u h items td tb G B.
  destruct (admissible_view_premises p env u _ h items (T4 p env u) G) as (N & R & D & T).
  unfold view_t in B |- *. rewrite flat_view_with in B |- *.
  apply in_map_iff in B. destruct B as (y & BY & Y).
  apply arrangement_in in Y.
  destruct y as [yid yk yd]. unfold blk_t, blk in BY. cbn [item_dec] in BY.
  destruct yd as [q|tr|w].
  - cbn in BY. destruct (q_vu q <=? td); discriminate BY.
  - cbn [TB_of tb_vu] in BY. destruct (tr_vu tr <=? td) eqn:L; [discriminate BY|].
    injection BY as <-. apply Nat.leb_gt in L.
    apply In_nth_error in Y. destruct Y as (n & Y).
    destruct (T n yid yk tr Y) as (_ & j & q & _ & J & V).
    set (x := mkItem (tr_qref tr) KQ (DQ q)).
    assert (X : In x items) by exact (nth_error_In _ _ J).
    exists (QB_of q). split; [|split; [|split]].
    + apply in_map_iff. exists x. split.
      * unfold blk_t, blk, x. cbn [item_dec qb_vu QB_of].
        destruct (q_vu q <=? td) eqn:L'; [apply Nat.leb_le in L'; lia|reflexivity].
      * apply (Permutation_in _ (Permutation_sym (arrangement_perm_items items N R))).
        exact X.
    + cbn. exact (proj1 (D x X) q eq_refl).
    + cbn. lia.
    + cbn. exact L.
  - discriminate BY.
Qed.

Print Assumptions independent_T5_b_from_T1'.
Print Assumptions items2_premises.
Print Assumptions independent_mis_f0.
Print Assumptions independent_mis_f1.
Print Assumptions independent_mis_f5.
Print Assumptions independent_mis_not_f2.
Print Assumptions independent_view_items2.
Print Assumptions independent_rev_f0.
Print Assumptions independent_rev_f2.
Print Assumptions independent_rev_not_f5.
Print Assumptions independent_tb_shown_has_qb_shown.

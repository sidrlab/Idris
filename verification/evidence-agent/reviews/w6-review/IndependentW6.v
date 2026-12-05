(* Independent W6 definitions review (A1-r5 §12.1, §13.4), candidate e642574.
   Built on top of the candidate library in a temporary directory outside the
   repository; changes nothing in the candidate. Checks:
   1. hi_item and hiQ: every branch of Def. 12.1 literally; the types of
      HiItem, HiUnit; HiUnit has exactly the constructors HW and HOk;
   2. what hiQ keeps and what it erases: hiQ U₁ = hiQ U₂ holds exactly when
      both units are UnitW with the same reason, or both are UnitOk with the
      same header and item lists of the same length that agree pointwise on
      pid, kind and every decision of a non-KT element;
   3. shape: a literal reading of §13.4 on view(U) by structural recursion;
      pid_of is T5View.block_pid; shape and T5View.shape induce the same
      equality on views (the executor's decision on shape);
   4. concrete units: the decision of T is erased, the decisions of Q (DQ and
      the reason of DW) and of X are kept; header and order are kept; the pair
      form of shape separates head and tail where the flat pid list does not. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types InputSpec ViewSpec T5View HiQSpec.
Import ListNotations.

(* 1. Types and branches of Def. 12.1. *)
Check (mkHiItem : PropId -> Kind -> option Decision -> HiItem).
Check (hi_pid : HiItem -> PropId).
Check (hi_kind : HiItem -> Kind).
Check (hi_dec : HiItem -> option Decision).
Check (HW : Reason -> HiUnit).
Check (HOk : Header -> list HiItem -> HiUnit).
Check (hi_item : Item -> HiItem).
Check (hiQ : Unit -> HiUnit).
Check (pid_of : Block -> option PropId).
Check (HiQSpec.shape : View -> list (option PropId * list (option PropId))).

Lemma independent_HiUnit_cases : forall x : HiUnit,
  (exists w, x = HW w) \/ (exists h l, x = HOk h l).
Proof. intros [w|h l]; [left; exists w|right; exists h, l]; reflexivity. Qed.

Lemma independent_HiItem_eta : forall x : HiItem,
  x = mkHiItem (hi_pid x) (hi_kind x) (hi_dec x).
Proof. intros [p k d]; reflexivity. Qed.

Lemma independent_hi_literal :
  (forall pid d, hi_item (mkItem pid KQ d) = mkHiItem pid KQ (Some d)) /\
  (forall pid qr d, hi_item (mkItem pid (KT qr) d) = mkHiItem pid (KT qr) None) /\
  (forall pid g d, hi_item (mkItem pid (KX g) d) = mkHiItem pid (KX g) (Some d)).
Proof. repeat split. Qed.

Lemma independent_hiQ_literal :
  (forall w, hiQ (UnitW w) = HW w) /\
  (forall h items, hiQ (UnitOk h items) = HOk h (map hi_item items)).
Proof. split; reflexivity. Qed.

(* 2. Exactly what hiQ keeps. *)
Definition is_T (k : Kind) : bool := match k with KT _ => true | _ => false end.

Definition hi_rel (i j : Item) : Prop :=
  item_pid i = item_pid j /\ item_kind i = item_kind j /\
  (is_T (item_kind i) = false -> item_dec i = item_dec j).

Lemma independent_hi_item_iff : forall i j, hi_item i = hi_item j <-> hi_rel i j.
Proof.
  intros [p k d] [p' k' d']. unfold hi_rel. cbn [item_pid item_kind item_dec]. split.
  - destruct k as [|qr|g], k' as [|qr'|g']; cbn; intro E; inversion E; subst;
      repeat split; intro F; first [reflexivity | discriminate F].
  - intros (P & K & D). subst p' k'.
    destruct k as [|qr|g]; cbn in D |- *;
      [rewrite D by reflexivity | reflexivity | rewrite D by reflexivity]; reflexivity.
Qed.

Lemma map_eq_Forall2 : forall (A B : Type) (f : A -> B) l1 l2,
  map f l1 = map f l2 <-> Forall2 (fun a b => f a = f b) l1 l2.
Proof.
  intros A B f l1. induction l1 as [|a l1 IH]; intros [|b l2]; cbn.
  - split; [constructor|reflexivity].
  - split; intro H; [discriminate H|inversion H].
  - split; intro H; [discriminate H|inversion H].
  - split; intro H.
    + injection H as E1 E2. constructor; [exact E1|apply IH; exact E2].
    + inversion H; subst. f_equal; [assumption|apply IH; assumption].
Qed.

Lemma Forall2_weaken : forall (A B : Type) (R S : A -> B -> Prop),
  (forall a b, R a b -> S a b) -> forall l1 l2, Forall2 R l1 l2 -> Forall2 S l1 l2.
Proof. intros A B R S RS l1 l2 F. induction F; constructor; auto. Qed.

Definition hi_equiv (U1 U2 : Unit) : Prop :=
  match U1, U2 with
  | UnitW w1, UnitW w2 => w1 = w2
  | UnitOk h1 l1, UnitOk h2 l2 => h1 = h2 /\ Forall2 hi_rel l1 l2
  | _, _ => False
  end.

Lemma independent_hiQ_eq_iff : forall U1 U2, hiQ U1 = hiQ U2 <-> hi_equiv U1 U2.
Proof.
  intros [h1 l1|w1] [h2 l2|w2]; cbn; split; intro H;
    try discriminate H; try contradiction.
  - injection H as -> E. split; [reflexivity|].
    apply (proj1 (map_eq_Forall2 _ _ hi_item l1 l2)) in E.
    apply (Forall2_weaken _ _ _ _ (fun a b X => proj1 (independent_hi_item_iff a b) X)).
    exact E.
  - destruct H as [-> F]. f_equal. apply map_eq_Forall2.
    apply (Forall2_weaken _ _ _ _ (fun a b X => proj2 (independent_hi_item_iff a b) X)).
    exact F.
  - injection H as ->. reflexivity.
  - subst. reflexivity.
Qed.

(* 3. shape. A literal reading of §13.4 on §12.2 view(U) by recursion. *)
Definition tail_pids_lit (p : PropId) (all : list Item) : list (option PropId) :=
  flat_map (fun j => match item_kind j with
                     | KT qr => if id_eq_dec qr p then [pid_of (blk j)] else []
                     | _ => [] end) all.
Definition groups_pids_lit (all l : list Item) :
    list (option PropId * list (option PropId)) :=
  flat_map (fun i => match item_kind i with
                     | KT _ => []
                     | _ => [(pid_of (blk i), tail_pids_lit (item_pid i) all)] end) l.
Definition shape_lit (U : Unit) : list (option PropId * list (option PropId)) :=
  match U with
  | UnitW _ => [(None, [])]
  | UnitOk _ items => groups_pids_lit items items
  end.

Lemma tail_pids_lit_eq : forall p all,
  map pid_of (map blk (filter (refers_to p) all)) = tail_pids_lit p all.
Proof.
  intros p all. unfold tail_pids_lit. induction all as [|j js IH]; [reflexivity|].
  cbn [filter flat_map]. unfold refers_to at 1.
  destruct (item_kind j) as [|qr|g]; cbn [app]; try exact IH.
  destruct (id_eq_dec qr p); cbn [app map]; rewrite IH; reflexivity.
Qed.

Lemma groups_pids_lit_eq : forall all l,
  map (fun g => (pid_of (ViewSpec.head g), map pid_of (ViewSpec.tail g)))
    (map (fun i => mkGroup (blk i) (map blk (filter (refers_to (item_pid i)) all)))
      (filter is_head l)) = groups_pids_lit all l.
Proof.
  intros all l. unfold groups_pids_lit. induction l as [|i l IH]; [reflexivity|].
  cbn [filter flat_map]. unfold is_head at 1.
  destruct (item_kind i) as [|qr|g]; cbn [map app ViewSpec.head ViewSpec.tail];
    rewrite ?IH, ?tail_pids_lit_eq; reflexivity.
Qed.

Lemma independent_shape_literal : forall U, HiQSpec.shape (view U) = shape_lit U.
Proof.
  intros [h items|w]; [|reflexivity].
  unfold HiQSpec.shape, view, view_with. cbn [snd shape_lit].
  apply groups_pids_lit_eq.
Qed.

(* head and tail in HiQSpec.shape are the Group projections of ViewSpec. *)
Lemma independent_shape_projections : forall V,
  HiQSpec.shape V =
    map (fun g => (pid_of (ViewSpec.head g), map pid_of (ViewSpec.tail g))) (snd V).
Proof. reflexivity. Qed.

(* The executor's decision on shape: pid_of is T5View.block_pid, and the pair
   form of §13.4 and the list form head :: tail of T5View give the same
   equality of views. *)
Lemma independent_pid_of_block_pid : forall b, pid_of b = block_pid b.
Proof. reflexivity. Qed.

Lemma independent_shape_T5View : forall V,
  T5View.shape V = map (fun p => fst p :: snd p) (HiQSpec.shape V).
Proof.
  intros V. unfold T5View.shape, HiQSpec.shape. rewrite map_map.
  apply map_ext. intro g. reflexivity.
Qed.

Lemma map_inj : forall (A B : Type) (f : A -> B), (forall a b, f a = f b -> a = b) ->
  forall l1 l2, map f l1 = map f l2 -> l1 = l2.
Proof.
  intros A B f I l1. induction l1 as [|a l1 IH]; intros [|b l2] E; cbn in E;
    try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply I; exact E1|apply IH; exact E2].
Qed.

Lemma independent_shape_equiv : forall V1 V2,
  HiQSpec.shape V1 = HiQSpec.shape V2 <-> T5View.shape V1 = T5View.shape V2.
Proof.
  intros V1 V2. rewrite !independent_shape_T5View. split; intro E; [rewrite E; reflexivity|].
  apply (map_inj _ _ (fun p => fst p :: snd p)); [|exact E].
  intros [a l] [b m] F. cbn in F. injection F as -> ->. reflexivity.
Qed.

(* 4. Concrete units. *)
Definition p1 : PropId := mkId 1.
Definition p2 : PropId := mkId 2.
Definition p3 : PropId := mkId 3.
Definition ctx0 : RequestContext := mkContext (mkId 0) (mkId 0) (mkId 0) (mkId 0) None.
Definition hd0 : Header := mkHeader (mkId 1) (mkId 0) (mkId 0) ctx0 5.
Definition hd1 : Header := mkHeader (mkId 1) (mkId 0) (mkId 0) ctx0 6.
Definition quote (vu : Time) : QuoteOut :=
  mkQuote p1 [97] (mkId 1) 0 1 (mkId 1) (mkId 1) (mkId 1) 0 (mkId 0) (mkId 0) NoClaim vu.
Definition trans (segs : list Seg) : TransOut :=
  mkTrans p2 p1 (mkId 1) 0 1 (mkId 2) segs Unreviewed (mkId 9) (mkId 3) (mkId 4) None 10.

Definition itemsDT := [mkItem p1 KQ (DQ (quote 10)); mkItem p2 (KT p1) (DT (trans [mkSeg 0 1 [98]]));
                       mkItem p3 (KX 7) (DW unsupported_type)].
Definition itemsDT' := [mkItem p1 KQ (DQ (quote 10)); mkItem p2 (KT p1) (DT (trans [mkSeg 0 1 [99]]));
                        mkItem p3 (KX 7) (DW unsupported_type)].
Definition itemsDW := [mkItem p1 KQ (DQ (quote 10)); mkItem p2 (KT p1) (DW missing_payload);
                       mkItem p3 (KX 7) (DW unsupported_type)].

(* The decision of T is erased: DT with two responses and DW give one hiQ. *)
Example ex_T_erased :
  hiQ (UnitOk hd0 itemsDT) = hiQ (UnitOk hd0 itemsDW) /\
  hiQ (UnitOk hd0 itemsDT) = hiQ (UnitOk hd0 itemsDT').
Proof. split; reflexivity. Qed.

Example ex_T_kept_position : hiQ (UnitOk hd0 itemsDT) =
  HOk hd0 [mkHiItem p1 KQ (Some (DQ (quote 10))); mkHiItem p2 (KT p1) None;
           mkHiItem p3 (KX 7) (Some (DW unsupported_type))].
Proof. reflexivity. Qed.

(* Q: the slice, the vu and the reason of a withheld Q are kept. *)
Example ex_Q_vu_kept :
  hiQ (UnitOk hd0 [mkItem p1 KQ (DQ (quote 10))]) <>
  hiQ (UnitOk hd0 [mkItem p1 KQ (DQ (quote 11))]).
Proof. discriminate. Qed.
Example ex_Q_reason_kept :
  hiQ (UnitOk hd0 [mkItem p1 KQ (DW missing_entry)]) <>
  hiQ (UnitOk hd0 [mkItem p1 KQ (DW evidence_revoked)]).
Proof. discriminate. Qed.
Example ex_Q_admit_kept :
  hiQ (UnitOk hd0 [mkItem p1 KQ (DQ (quote 10))]) <>
  hiQ (UnitOk hd0 [mkItem p1 KQ (DW permission_denied)]).
Proof. discriminate. Qed.
(* X keeps its decision. *)
Example ex_X_kept :
  hiQ (UnitOk hd0 [mkItem p3 (KX 7) (DW unsupported_type)]) <>
  hiQ (UnitOk hd0 [mkItem p3 (KX 7) (DW malformed_unit)]).
Proof. discriminate. Qed.
(* T keeps its basis and its position. *)
Example ex_T_basis_kept :
  hiQ (UnitOk hd0 [mkItem p2 (KT p1) (DW missing_payload)]) <>
  hiQ (UnitOk hd0 [mkItem p2 (KT p3) (DW missing_payload)]).
Proof. discriminate. Qed.
Example ex_order_kept :
  hiQ (UnitOk hd0 [mkItem p1 KQ (DQ (quote 10)); mkItem p3 (KX 7) (DW unsupported_type)]) <>
  hiQ (UnitOk hd0 [mkItem p3 (KX 7) (DW unsupported_type); mkItem p1 KQ (DQ (quote 10))]).
Proof. discriminate. Qed.
(* Header and the UnitW reason are kept; UnitW and UnitOk differ. *)
Example ex_header_kept : hiQ (UnitOk hd0 []) <> hiQ (UnitOk hd1 []).
Proof. discriminate. Qed.
Example ex_unitW :
  hiQ (UnitW stale_policy) <> hiQ (UnitW invalid_policy) /\
  hiQ (UnitW stale_policy) <> hiQ (UnitOk hd0 []).
Proof. split; discriminate. Qed.

(* shape on view: the T tail is fixed by KT, not by the T decision. *)
Example ex_shape :
  HiQSpec.shape (view (UnitOk hd0 itemsDT)) = [(Some p1, [Some p2]); (Some p3, [])] /\
  HiQSpec.shape (view (UnitOk hd0 itemsDW)) = [(Some p1, [Some p2]); (Some p3, [])] /\
  HiQSpec.shape (view (UnitW stale_policy)) = [(None, [])].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* The pair form separates head and tail: moving a T block from the tail of
   the Q group to a group of its own keeps the flat pid list and changes
   shape. *)
Definition QB1 := QB (QB_of (quote 10)).
Definition TB2 := TB (TB_of (trans [mkSeg 0 1 [98]])).
Definition V_tail : View := (Some hd0, [mkGroup QB1 [TB2]]).
Definition V_split : View := (Some hd0, [mkGroup QB1 []; mkGroup TB2 []]).
Example ex_shape_pair_form :
  map pid_of (flat V_tail) = map pid_of (flat V_split) /\
  HiQSpec.shape V_tail <> HiQSpec.shape V_split.
Proof. split; [reflexivity|discriminate]. Qed.

(* shape keeps only pids: a QB head and a WB head with the same pid have one
   shape, so T7-view needs the head equality as blocks besides shape. *)
Example ex_shape_pids_only :
  HiQSpec.shape (Some hd0, [mkGroup QB1 []]) =
  HiQSpec.shape (Some hd0, [mkGroup (WB (Some p1) (Some KQ) missing_entry) []]).
Proof. reflexivity. Qed.

Print Assumptions independent_HiUnit_cases.
Print Assumptions independent_HiItem_eta.
Print Assumptions independent_hi_literal.
Print Assumptions independent_hiQ_literal.
Print Assumptions independent_hi_item_iff.
Print Assumptions independent_hiQ_eq_iff.
Print Assumptions independent_shape_literal.
Print Assumptions independent_shape_projections.
Print Assumptions independent_pid_of_block_pid.
Print Assumptions independent_shape_T5View.
Print Assumptions independent_shape_equiv.
Print Assumptions ex_T_erased.
Print Assumptions ex_shape.
Print Assumptions ex_shape_pair_form.

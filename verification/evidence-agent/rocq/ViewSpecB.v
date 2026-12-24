(* W9. The observations of a unit of gate_b: hiQ, view, view_t, flat and shape by the formulas of
   A1-r5 §§12, 13.4, the label by the section on observations of research/evidence-agent/E0B.md at the
   tag e0b-frozen (DECISION §63), and ι on the observations of E0a. A quote is shown by the QBlock of E0a,
   a translation by its TBlock, only the label is new. A group is the pair of its head and its tail.
   Specification layer: no GateA*, GateB*, *Alg, *Refl or Theorems*. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types GenericSpec InputSpec ViewSpec HiQSpec
  ReviewSpec AdmissibleB.
Import ListNotations.

(* ---------- The label ---------- *)
(* compress(map fst V): V is ordered by the protocol, so each protocol of V is named once. *)
Definition protocols (V : list (ProtoId * ReportId)) : list ProtoId :=
  compress (fun x y => if id_eq_dec x y then true else false) (map fst V).
Definition lab_b (st : TStB) : TLabel := match st with
  | Unreviewed_b => MachineUnreviewed | Reviewed V => ReviewedBy (protocols V) end.

(* ---------- hiQ ---------- *)
Record HiItemB := mkHiItemB { hib_pid : PropId; hib_kind : Kind; hib_dec : option DecisionB }.
Inductive HiUnitB := HWb (why : ReasonB) | HOkb (h : Header) (hi_items : list HiItemB).
Definition hi_item_b (i : ItemB) : HiItemB := match i with
  | mkItemB pid KQ d => mkHiItemB pid KQ (Some d)
  | mkItemB pid (KT qr) _ => mkHiItemB pid (KT qr) None
  | mkItemB pid (KX g) d => mkHiItemB pid (KX g) (Some d) end.
Definition hiQ_b (U : UnitB) : HiUnitB := match U with
  | UnitWB w => HWb w | UnitOkB h items => HOkb h (map hi_item_b items) end.

(* ---------- view, flat, view_t ---------- *)
Inductive BlockB :=
| QBb (b : QBlock)
| TBb (b : TBlock)
| WBb (pid : option PropId) (k : option Kind) (why : ReasonB)
| XBb (pid : PropId) (k : Kind).
Definition TB_of_b (tr : TransOutB) : TBlock :=
  mkTBlock (trb_pid tr) (trb_qref tr) (trb_tlang tr) (trb_segs tr) (lab_b (trb_st tr))
    (trb_prov tr) (trb_mver tr) (trb_gl tr) (trb_vu tr) IsoBlock.
Definition blk_b (i : ItemB) : BlockB := match ib_dec i with
  | DQb q => QBb (QB_of q)
  | DTb tr => TBb (TB_of_b tr)
  | DWb w => WBb (Some (ib_pid i)) (Some (ib_kind i)) w end.
Definition ViewB : Type := (option Header * list (BlockB * list BlockB))%type.
Definition is_head_b (i : ItemB) : bool :=
  match ib_kind i with KQ | KX _ => true | KT _ => false end.
Definition refers_to_b (p : PropId) (j : ItemB) : bool := match ib_kind j with
  | KT qr => if id_eq_dec qr p then true else false | _ => false end.
Definition view_with_b (b : ItemB -> BlockB) (U : UnitB) : ViewB := match U with
  | UnitWB w => (None, [(WBb None None w, [])])
  | UnitOkB h items =>
      (Some h, map (fun i => (b i, map b (filter (refers_to_b (ib_pid i)) items)))
                   (filter is_head_b items)) end.
Definition view_b : UnitB -> ViewB := view_with_b blk_b.
Definition flat_b (V : ViewB) : list BlockB := concat (map (fun g => fst g :: snd g) (snd V)).
(* A block whose end is not after td becomes XB. *)
Definition blk_t_b (td : Time) (i : ItemB) : BlockB := match blk_b i with
  | QBb b => if qb_vu b <=? td then XBb (ib_pid i) (ib_kind i) else QBb b
  | TBb b => if tb_vu b <=? td then XBb (ib_pid i) (ib_kind i) else TBb b
  | WBb _ _ _ | XBb _ _ => blk_b i end.
Definition view_t_b (U : UnitB) (td : Time) : ViewB := view_with_b (blk_t_b td) U.

(* ---------- shape, T7-view ---------- *)
Definition pid_of_b (b : BlockB) : option PropId := match b with
  | QBb b => Some (qb_pid b) | TBb b => Some (tb_pid b) | WBb p _ _ => p | XBb p _ => Some p end.
Definition shape_b (V : ViewB) : list (option PropId * list (option PropId)) :=
  map (fun g => (pid_of_b (fst g), map pid_of_b (snd g))) (snd V).

(* ---------- ι on the observations of E0a ---------- *)
Definition iota_hi_item (i : HiItem) : HiItemB :=
  mkHiItemB (hi_pid i) (hi_kind i) (option_map iota_dec (hi_dec i)).
Definition iota_hi (x : HiUnit) : HiUnitB := match x with
  | HW w => HWb (Known_a w) | HOk h l => HOkb h (map iota_hi_item l) end.
Definition iota_blk (b : Block) : BlockB := match b with
  | QB b => QBb b | TB b => TBb b | WB p k w => WBb p k (Known_a w) | XB p k => XBb p k end.
Definition iota_view (v : View) : ViewB :=
  (fst v, map (fun g => (iota_blk (head g), map iota_blk (tail g))) (snd v)).

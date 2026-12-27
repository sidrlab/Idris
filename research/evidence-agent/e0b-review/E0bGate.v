(* The output of gate_b, AdmT_b, Admissible_b and the observations of ../E0B.md over the accepted
   types. No gate and no algorithm is imported. They check the formulas of the specification and are
   not a result of W9. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec GenericSpec
  AdmissibleA ViewSpec HiQSpec E0bReview.
Import ListNotations.

(* ---------- The output: A1-r5 §9.1 with the status TSt_b and two more reasons ---------- *)
Inductive ReasonB := Known_a (why : Reason) | By_review (why : ReviewReason).
Record TransOutB := mkTransB {
  trb_pid : PropId; trb_qref : PropId; trb_rev : RevId; trb_aoff : nat; trb_len : nat;
  trb_tlang : Lang; trb_segs : list Seg; trb_st : TStB; trb_rid : RecId;
  trb_prov : ProvId; trb_mver : ModelVer; trb_gl : option Digest; trb_vu : Time
}.
Inductive DecisionB := DQb (q : QuoteOut) | DTb (tr : TransOutB) | DWb (why : ReasonB).
Record ItemB := mkItemB { ib_pid : PropId; ib_kind : Kind; ib_dec : DecisionB }.
Inductive UnitB := UnitOkB (h : Header) (out_items : list ItemB) | UnitWB (why : ReasonB).

(* The translation of E0a with another status and another end. *)
Definition with_status (tr : TransOut) (st : TStB) (v : Time) : TransOutB :=
  mkTransB (tr_pid tr) (tr_qref tr) (tr_rev tr) (tr_aoff tr) (tr_len tr) (tr_tlang tr)
    (tr_segs tr) st (tr_rid tr) (tr_prov tr) (tr_mver tr) (tr_gl tr) v.
(* The embedding ι: the same value in the wider types. *)
Definition iota_st (st : TStA) : TStB := match st with Unreviewed => Unreviewed_b end.
Definition iota_dec (d : Decision) : DecisionB := match d with
  | DQ q => DQb q
  | DT tr => DTb (with_status tr (iota_st (tr_st tr)) (tr_vu tr))
  | DW w => DWb (Known_a w) end.
Definition on_items (f : Decision -> DecisionB) (items : list Item) : list ItemB :=
  map (fun i => mkItemB (item_pid i) (item_kind i) (f (item_dec i))) items.
Definition iota (U : Unit) : UnitB := match U with
  | UnitW w => UnitWB (Known_a w) | UnitOk h items => UnitOkB h (on_items iota_dec items) end.

(* CC read from the unit: q is the quote that tr refers to. *)
Definition cc_of (q : QuoteOut) (tr : TransOut) : CC :=
  mkCC (tr_rev tr) (tr_aoff tr) (tr_len tr) (q_txt q) (tr_tlang tr) (tr_segs tr)
    (tr_prov tr) (tr_mver tr) (tr_gl tr).

(* ---------- The end of a translation ---------- *)
(* v is the least of cap and of the ends of the Accepts in force. *)
Definition EndOK (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t cap v : Time)
    : Prop :=
  MinOK t cap (fun b => exists g rp, Has pi rv g /\ ValidAcc p pi cc t g rp /\
    b = rc_exp (rep_core rp)) v.

(* ---------- AdmT_b and Admissible_b ---------- *)
Definition AT1b (items : list ItemB) (i j : nat) (qr : PropId) (q : QuoteOut) : Prop :=
  j < i /\ nth_error items j = Some (mkItemB qr KQ (DQb q)).
(* AT5 and AT6 read only the segments of a translation. *)
Definition as_a (tr : TransOutB) : TransOut :=
  mkTrans (trb_pid tr) (trb_qref tr) (trb_rev tr) (trb_aoff tr) (trb_len tr) (trb_tlang tr)
    (trb_segs tr) Unreviewed (trb_rid tr) (trb_prov tr) (trb_mver tr) (trb_gl tr) (trb_vu tr).
Definition AT8b (rp : ReviewParams) (rv : option Registry) (e : Env) (id qr : PropId)
    (q : QuoteOut) (r : PepRecord) (vT vD : Time) (tr : TransOutB) : Prop :=
  tr = mkTransB id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r) (trb_segs tr) (trb_st tr)
    (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r) (trb_vu tr) /\
  let cc := canonT q r (trb_segs tr) in
  Status rp (env_policy e) rv cc (env_t e) (Admitted_as (trb_st tr)) /\
  EndOK rp (env_policy e) rv cc (env_t e) (Nat.min (Nat.min vT vD) (q_vu q)) (trb_vu tr).

Definition AdmT_b (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry)
    (payload : Payload) (items : list ItemB) (i : nat) (s : SItem) (tr : TransOutB) : Prop :=
  match s with
  | ST id qr =>
    exists j q b tp r src vT vD,
      AT1b items i j qr q /\ AT2 p payload id b tp /\ AT3 e tp r /\
      AT4 p e q tp r /\ AT5 p r (as_a tr) /\ AT6 p e q src (as_a tr) /\
      AT7 e q r vT vD /\ AT8b rp rv e id qr q r vT vD tr
  | _ => False
  end.

Definition Admissible_b (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) (out : UnitB) : Prop :=
  forall h items, out = UnitOkB h items ->
  exists sk, gp_dec_sk p (sb u) = Some sk /\
    AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun item => (ib_pid item, ib_kind item)) items =
      map (fun s => (pid s, kind s)) (sk_items sk) /\
    (forall i item s, nth_error items i = Some item ->
      nth_error (sk_items sk) i = Some s ->
      (forall q, ib_dec item = DQb q ->
        AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q) /\
      (forall tr, ib_dec item = DTb tr -> AdmT_b p rp e rv (pay u) items i s tr) /\
      (forall id tag body, s = SX id tag body -> ib_dec item = DWb (Known_a unsupported_type))).

(* ---------- Observations ---------- *)
(* The label names each protocol of V once. *)
Definition lab_b (st : TStB) : TLabel := match st with
  | Unreviewed_b => MachineUnreviewed
  | Reviewed V => ReviewedBy (compress (fun x y => if id_eq_dec x y then true else false) (map fst V))
  end.
Record HiItemB := mkHiItemB { hib_pid : PropId; hib_kind : Kind; hib_dec : option DecisionB }.
Inductive HiUnitB := HWb (why : ReasonB) | HOkb (h : Header) (hi_items : list HiItemB).
Definition hi_item_b (i : ItemB) : HiItemB := match i with
  | mkItemB pid KQ d => mkHiItemB pid KQ (Some d)
  | mkItemB pid (KT qr) _ => mkHiItemB pid (KT qr) None
  | mkItemB pid (KX g) d => mkHiItemB pid (KX g) (Some d) end.
Definition hiQ_b (U : UnitB) : HiUnitB := match U with
  | UnitWB w => HWb w | UnitOkB h items => HOkb h (map hi_item_b items) end.

Inductive BlockB :=
| QBb (b : QBlock) | TBb (b : TBlock)
| WBb (pid : option PropId) (k : option Kind) (why : ReasonB) | XBb (pid : PropId) (k : Kind).
Definition TB_of_b (tr : TransOutB) : TBlock :=
  mkTBlock (trb_pid tr) (trb_qref tr) (trb_tlang tr) (trb_segs tr) (lab_b (trb_st tr))
    (trb_prov tr) (trb_mver tr) (trb_gl tr) (trb_vu tr) IsoBlock.
Definition blk_b (i : ItemB) : BlockB := match ib_dec i with
  | DQb q => QBb (QB_of q) | DTb tr => TBb (TB_of_b tr)
  | DWb w => WBb (Some (ib_pid i)) (Some (ib_kind i)) w end.
Definition blk_t_b (td : Time) (i : ItemB) : BlockB := match blk_b i with
  | QBb b => if qb_vu b <=? td then XBb (ib_pid i) (ib_kind i) else QBb b
  | TBb b => if tb_vu b <=? td then XBb (ib_pid i) (ib_kind i) else TBb b
  | b => b end.
Definition ViewB : Type := (option Header * list (BlockB * list BlockB))%type.
Definition is_head_b (i : ItemB) : bool := match ib_kind i with KT _ => false | _ => true end.
Definition refers_to_b (p : PropId) (j : ItemB) : bool := match ib_kind j with
  | KT qr => if id_eq_dec qr p then true else false | _ => false end.
Definition view_with_b (b : ItemB -> BlockB) (U : UnitB) : ViewB := match U with
  | UnitWB w => (None, [(WBb None None w, [])])
  | UnitOkB h items => (Some h, map (fun i => (b i, map b (filter (refers_to_b (ib_pid i)) items)))
      (filter is_head_b items)) end.
Definition view_b : UnitB -> ViewB := view_with_b blk_b.
Definition view_t_b (U : UnitB) (td : Time) : ViewB := view_with_b (blk_t_b td) U.

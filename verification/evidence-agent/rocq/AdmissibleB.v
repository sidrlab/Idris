(* W9. The output of gate_b, the embedding of the units of E0a, the claim read from a unit, AdmT_b and
   Admissible_b. Formulas follow the sections on the output and on the admissibility predicate of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63). AT1-AT7 are those of A1-r5 §11.
   Specification layer: no GateA*, GateB*, *Alg, *Refl or Theorems*. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec AdmissibleA ReviewSpec.
Import ListNotations.

(* ---------- The output: A1-r5 §9 with the status TSt_b and two more reasons ---------- *)
(* Known_a keeps every reason of E0a, By_review adds the two reasons of the reviews. *)
Inductive ReasonB := Known_a (why : Reason) | By_review (why : ReviewReason).
Record TransOutB := mkTransB {
  trb_pid : PropId; trb_qref : PropId; trb_rev : RevId; trb_aoff : nat; trb_len : nat;
  trb_tlang : Lang; trb_segs : list Seg; trb_st : TStB; trb_rid : RecId;
  trb_prov : ProvId; trb_mver : ModelVer; trb_gl : option Digest; trb_vu : Time
}.
Inductive DecisionB := DQb (q : QuoteOut) | DTb (tr : TransOutB) | DWb (why : ReasonB).
Record ItemB := mkItemB { ib_pid : PropId; ib_kind : Kind; ib_dec : DecisionB }.
Inductive UnitB := UnitOkB (h : Header) (out_items : list ItemB) | UnitWB (why : ReasonB).
(* is_fact, false for a translation of any status. *)
Definition is_fact_b (d : DecisionB) : Prop := exists q, d = DQb q.

(* ---------- The embedding ι ---------- *)
(* τ[st := st, vu := v], the translation of E0a with another status and another end. *)
Definition with_status (tr : TransOut) (st : TStB) (v : Time) : TransOutB :=
  mkTransB (tr_pid tr) (tr_qref tr) (tr_rev tr) (tr_aoff tr) (tr_len tr) (tr_tlang tr)
    (tr_segs tr) st (tr_rid tr) (tr_prov tr) (tr_mver tr) (tr_gl tr) v.
(* ι keeps the value and changes the type. *)
Definition iota_st (st : TStA) : TStB := match st with Unreviewed => Unreviewed_b end.
Definition iota_dec (d : Decision) : DecisionB := match d with
  | DQ q => DQb q
  | DT tr => DTb (with_status tr (iota_st (tr_st tr)) (tr_vu tr))
  | DW w => DWb (Known_a w) end.
(* The same elements in the same order, f gives the decisions. *)
Definition on_items (f : Decision -> DecisionB) (items : list Item) : list ItemB :=
  map (fun i => mkItemB (item_pid i) (item_kind i) (f (item_dec i))) items.
Definition iota (U : Unit) : UnitB := match U with
  | UnitW w => UnitWB (Known_a w) | UnitOk h items => UnitOkB h (on_items iota_dec items) end.

(* ---------- ccOf(q,τ), the claim read from the unit ---------- *)
(* q is the quote that the translation refers to. The same formula for a unit of gate_a and of gate_b. *)
Definition cc_of (q : QuoteOut) (tr : TransOut) : CC :=
  mkCC (tr_rev tr) (tr_aoff tr) (tr_len tr) (q_txt q) (tr_tlang tr) (tr_segs tr)
    (tr_prov tr) (tr_mver tr) (tr_gl tr).
Definition cc_b (q : QuoteOut) (tr : TransOutB) : CC :=
  mkCC (trb_rev tr) (trb_aoff tr) (trb_len tr) (q_txt q) (trb_tlang tr) (trb_segs tr)
    (trb_prov tr) (trb_mver tr) (trb_gl tr).

(* ---------- The end of a translation ---------- *)
(* Ends, the ends of the Accepts of cc that act at t. *)
Definition Ends (pb : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t b : Time) : Prop :=
  exists g rp, Has pi rv g /\ ValidAcc pb pi cc t g rp /\ b = rc_exp (rep_core rp).
(* v = min({cap} ∪ Ends). Every end of Ends lies after t, so the bound t of MinOK excludes none. *)
Definition EndOK (pb : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t cap v : Time)
    : Prop := MinOK t cap (Ends pb pi rv cc t) v.

(* ---------- AdmT_b ---------- *)
Definition AT1b (items : list ItemB) (i j : nat) (qr : PropId) (q : QuoteOut) : Prop :=
  j < i /\ nth_error items j = Some (mkItemB qr KQ (DQb q)).
(* AT5, AT6 and the clause (d) of T5 read only the segments and the length of a translation. *)
Definition as_a (tr : TransOutB) : TransOut :=
  mkTrans (trb_pid tr) (trb_qref tr) (trb_rev tr) (trb_aoff tr) (trb_len tr) (trb_tlang tr)
    (trb_segs tr) Unreviewed (trb_rid tr) (trb_prov tr) (trb_mver tr) (trb_gl tr) (trb_vu tr).
(* The status and the end are taken for the claim of the basis q, of the record r and of the segments. *)
Definition AT8b (pb : ReviewParams) (rv : option Registry) (e : Env) (id qr : PropId)
    (q : QuoteOut) (r : PepRecord) (vT vD : Time) (tr : TransOutB) : Prop :=
  tr = mkTransB id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r) (trb_segs tr) (trb_st tr)
    (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r) (trb_vu tr) /\
  let cc := canonT q r (trb_segs tr) in
  Status pb (env_policy e) rv cc (env_t e) (Admitted_as (trb_st tr)) /\
  EndOK pb (env_policy e) rv cc (env_t e) (Nat.min (Nat.min vT vD) (q_vu q)) (trb_vu tr).
(* No translation is admissible at an element that is not ST. *)
Definition AdmT_b (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry)
    (payload : Payload) (items : list ItemB) (i : nat) (s : SItem) (tr : TransOutB) : Prop :=
  match s with
  | ST id qr =>
    exists j q b tp r src vT vD,
      AT1b items i j qr q /\ AT2 p payload id b tp /\ AT3 e tp r /\
      AT4 p e q tp r /\ AT5 p r (as_a tr) /\ AT6 p e q src (as_a tr) /\
      AT7 e q r vT vD /\ AT8b pb rv e id qr q r vT vD tr
  | _ => False
  end.

(* ---------- Admissible_b: Admissible_a with AdmT_b in the place of AdmT_a ---------- *)
Definition Admissible_b (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry)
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
      (forall tr, ib_dec item = DTb tr -> AdmT_b p pb e rv (pay u) items i s tr) /\
      (forall id tag body, s = SX id tag body -> ib_dec item = DWb (Known_a unsupported_type))).

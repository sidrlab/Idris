(* W9. The output of gate_b. Formulas follow research/evidence-agent/E0B.md at the tag e0b-frozen
   (DECISION §63).
   Specification layer: no GateA*, GateB*, *Alg, *Refl or Theorems*. *)
From Idris Require Import Types PolicyTypes W2Types ReviewSpec.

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

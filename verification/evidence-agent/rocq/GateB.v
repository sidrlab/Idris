(* W9. gate_b, the second pass over the output of the accepted gate_a. It reads the status and the end of
   each released translation and changes nothing else. Formulas follow the section on the output of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63). *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types InputSpec GateA ReviewSpec AdmissibleB ReviewAlg.
Import ListNotations.

(* The quote of the unit with the pid qr. *)
Definition basis_in (items : list Item) (qr : PropId) : option QuoteOut :=
  find_basis qr (map (fun i => (item_pid i, item_dec i)) items).
(* A released translation has its basis in the unit, so gate_a never leads to missing_basis here. *)
Definition dec_b (pb : ReviewParams) (pi : Policy) (rv : option Registry) (t : Time)
    (items : list Item) (d : Decision) : DecisionB := match d with
  | DQ q => DQb q
  | DW w => DWb (Known_a w)
  | DT tr => match basis_in items (tr_qref tr) with
    | None => DWb (Known_a missing_basis)
    | Some q => match st_b pb pi rv (cc_of q tr) t with
      | Withheld w => DWb (By_review w)
      | Admitted_as st => DTb (with_status tr st (end_b pb pi rv (cc_of q tr) t (tr_vu tr)))
      end end end.
Definition review (pb : ReviewParams) (pi : Policy) (rv : option Registry) (t : Time) (U : Unit) : UnitB := match U with
  | UnitW w => UnitWB (Known_a w)
  | UnitOk h items => UnitOkB h (on_items (dec_b pb pi rv t items) items) end.
Definition gate_b (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) : UnitB := review pb (env_policy e) rv (env_t e) (gate_a p e u).

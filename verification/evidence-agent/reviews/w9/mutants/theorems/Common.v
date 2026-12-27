(* W9 mutants of the theorems: the inputs of the releases of ExamplesB. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types GateA ExamplesA ReviewSpec ExamplesB.
Import ListNotations.
Definition env_at (t : Time) : Env := mkEnv manifest (policy ABC) [old_policy] [record0] ctx t.
Definition input (pl : Payload) : RawUnit := mkRawUnit [] pl.
Definition no_rows : Registry := mkRegistry (mkId 2) EF [].
(* The release 4: an Accept of B with the end 12, the translation of gate_a ends at 14. *)
Definition until_12 : Registry := mkRegistry (mkId 2) EF [dated 1 12 2 2 B Accept].
(* gate_a at the times of these releases. *)
Definition of_a (t : Time) : Unit := UnitOk (mkHeader (mkId 7) (mkId 5) (mkId 2) ctx t)
  [mkItem qid KQ (DQ (quote0 verified0 28)); mkItem tid (KT qid) (DT (trans0 test_provider 14));
   mkItem xid (KX 99) (DW unsupported_type)].
Example gate_a_releases : gate_a p0 (env_at 10) (input body) = of_a 10 /\
  gate_a p0 (env_at 11) (input body) = of_a 11.
Proof. vm_compute. split; reflexivity. Qed.

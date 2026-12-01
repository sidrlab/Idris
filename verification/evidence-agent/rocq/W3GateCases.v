(* W3 integration check; direct semantic witnesses live in ExamplesW3. *)
From Idris Require Import W2Types GateA ExamplesA AdmissibleA GateASound.
From Stdlib Require Import List.
Import ListNotations.
Example positive_gate_semantics :
  Admissible_a p0 (env manifest current [old_policy] [record0]) (mkRawUnit [] body)
    (result ok_quote (DT (trans0 test_provider 14))).
Proof. rewrite <- assembled_exact_output. apply T4. Qed.

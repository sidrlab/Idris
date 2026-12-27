From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types GateA ExamplesA.
Import ListNotations.

Definition request (loc : Lang) (sel : option RevId) :=
  mkContext (mkId 1) (mkId 2) (mkId 3) loc sel.
Definition single := mkSk (mkId 7) [SQ qid (eid entry) 0 4 None].
Definition issue c :=
  gate_a (params all_boundaries single provider_parse)
    (mkEnv manifest current [] [] c 10) (mkRawUnit [] []).
Definition output c d :=
  UnitOk (mkHeader (mkId 7) (mkId 5) (mkId 2) c 10) [mkItem qid KQ d].

Example f007 :
  let a := request (mkId 4) None in
  let b := request (mkId 4) (Some (mkId 42)) in
  let c := request (mkId 5) None in
  let d := DQ (quote0 NoClaim 28) in
  issue a = output a d /\
  issue b = output b (DW context_mismatch) /\
  issue c = output c d /\
  issue a <> issue b /\ issue a <> issue c.
Proof. vm_compute. repeat split; discriminate. Qed.

Print Assumptions f007.

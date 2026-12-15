(* F-004. One schema, a fixed request and a fixed current policy. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes PolicyAlg PolicyRefl W2Types
  PepSpec PepAlg PepRefl GateA NonVacuityA ExamplesW7.
From Idris Require ExamplesA.
Import ListNotations.

Definition release_only :=
  mkPolicy (mkId 1) 0 100 [rho 1 citation; rho 2 translation; rho 4 derived_display]
    [] [] [] [] [].
Definition run_history (h : list Policy) :=
  gate_a P0 (mkEnv M1 release_only h [r_w b0] c_w t_w) (unit_T b1 b0).
Definition expected (d : Decision) :=
  UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_i); mkItem (mkId 2) (KT (mkId 1)) d].

Example history_scope :
  policy_id release_only = rec_ppid (r_w b0) /\
  policy_id Pi_w = policy_id release_only /\ Pi_w <> release_only /\
  eval release_only (historical_req (r_w b0)) = Unknown /\
  eval Pi_w (historical_req (r_w b0)) = Allow /\
  map (fun h => rec_polb scheme0 h (r_w b0))
      [[Pi_w]; [release_only]; [Pi_w; release_only]] = [true; false; false] /\
  run_history [Pi_w] = expected (DT trans_w) /\
  run_history [release_only] = expected (DW invalid_record) /\
  run_history [Pi_w; release_only] = expected (DW invalid_record).
Proof. vm_compute. repeat split; discriminate. Qed.

(* If both reads resolve through one function, the historical permission
   transfers at the same address and Decide time. No store is assumed globally. *)
Lemma same_address_decide :
  forall (read : PolicyId -> option Policy) (s : Scheme) (e : Env) (r : PepRecord),
    read (policy_id (env_policy e)) = Some (env_policy e) ->
    (forall pi, In pi (env_h e) -> read (policy_id pi) = Some pi) ->
    rec_ppid r = policy_id (env_policy e) ->
    rec_polb s (env_h e) r = true ->
    eval (env_policy e) (historical_req r) = Allow.
Proof.
  intros read s e r Cur Hist Id Ok.
  apply L8_1_pol in Ok.
  destruct Ok as (pi & _ & Member & Key & _ & _ & Permit).
  specialize (Hist pi Member).
  rewrite Key, Id, Cur in Hist.
  injection Hist as Eq. rewrite Eq. apply L5_1. exact Permit.
Qed.

(* Control from ExamplesA: another revision can refuse a new external
   request while still permitting the release of the earlier result. *)
Section DifferentAddress.
  Import ExamplesA.
  Example different_address :
    let now := new_policy [cite; trans; display;
      assume_deny 4 external_model (OneOf [test_provider]) 19] in
    policy_id now <> rec_ppid record0 /\
    eval old_policy (historical_req record0) = Allow /\
    eval now (release_req ctx test_rev external_model (Some test_provider) 10)
      = Deny RuleDenied /\
    with_t p0 now [old_policy] [record0] body =
      result ok_quote (DT (trans0 test_provider 14)).
  Proof. vm_compute. repeat split; discriminate. Qed.
End DifferentAddress.

Print Assumptions history_scope.
Print Assumptions same_address_decide.
Print Assumptions different_address.

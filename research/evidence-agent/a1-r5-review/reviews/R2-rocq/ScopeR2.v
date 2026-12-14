(* Synthetic probes for A1-r5 §§8, 10–13 on the accepted W7 witnesses. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes PolicyAlg W2Types PepSpec GateA
  AdmissibleA GateASound HiQSpec ViewSpec NonVacuitySpec NonVacuityA ExamplesW7.
Import ListNotations.

Definition input := unit_T b1 b0.
Definition pair_out (d : Decision) :=
  UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_i); mkItem (mkId 2) (KT (mkId 1)) d].

(* R2-01. Remove only the external_model rule, keeping the symbolic id. *)
Definition pi_release :=
  mkPolicy (mkId 1) 0 100 [rho 1 citation; rho 2 translation; rho 4 derived_display]
    [] [] [] [] [].
Definition with_history (hist : list Policy) :=
  mkEnv M1 pi_release hist [r_w b0] c_w t_w.

Example history_scope :
  policy_id pi_release = policy_id Pi_w /\ pi_release <> Pi_w /\
  eval pi_release (historical_req (r_w b0)) = Unknown /\
  eval Pi_w (historical_req (r_w b0)) = Allow /\
  gate_a P0 (with_history [Pi_w]) input = pair_out (DT trans_w) /\
  gate_a P0 (with_history [pi_release]) input = pair_out (DW invalid_record) /\
  gate_a P0 (with_history [Pi_w; pi_release]) input = pair_out (DW invalid_record).
Proof. vm_compute. repeat split; discriminate. Qed.

(* R2-02. Use unmodified W7 inputs throughout. The actual output contains DT. *)
Example issued_translation :
  gate_a P0 (env_i b0) input = pair_out (DT trans_w).
Proof. exact witness_i_P0. Qed.

Example admissible_refusal : forall why,
  Admissible_a P0 (env_i b0) input (pair_out (DW why)).
Proof.
  intros why h items E. unfold pair_out in E. injection E as <- <-.
  pose proof (T4 P0 (env_i b0) input) as A. rewrite issued_translation in A.
  destruct (A _ _ eq_refl) as (sk & dec & unit & hdr & align & checks).
  exists sk. split; [exact dec|]. split; [exact unit|]. split; [exact hdr|].
  split; [exact align|].
  intros [|[|i]] it s I S.
  - destruct (checks 0 it s I S) as (Q & _ & X).
    split; [exact Q|]. split; [|exact X].
    injection I as <-. intros tr F. discriminate.
  - injection I as <-. split; [intros q F; discriminate|].
    split; [intros tr F; discriminate|].
    change (Some sk1 = Some sk) in dec. injection dec as <-.
    injection S as <-. intros id tag bytes F. discriminate.
  - destruct i; discriminate I.
Qed.

Example same_projection_different_view : forall why,
  hiQ (pair_out (DW why)) = hiQ (gate_a P0 (env_i b0) input) /\
  view (pair_out (DW why)) <> view (gate_a P0 (env_i b0) input).
Proof. intro why. rewrite issued_translation. split; [reflexivity|discriminate]. Qed.

Print Assumptions history_scope.
Print Assumptions issued_translation.
Print Assumptions admissible_refusal.
Print Assumptions same_projection_different_view.

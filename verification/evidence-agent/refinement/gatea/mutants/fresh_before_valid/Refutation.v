(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: G4 is checked before G3. A policy that is both invalid and past its end is refused
   as stale, where the model names the first of the two steps. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require W2Types GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

(* A rule in force from 60 until 60; the moment is 100, the end of the policy. *)
Definition pi : policy_Policy_t := policy (vec [rule 60%u64]).
Definition u : W2Types.RawUnit := W2Types.mkRawUnit [] [].

Example it_is_refused_as_stale :
  gate_gate_a graphemes (enough_gate no_manifest pi (Some unknown)) yes 4%u64 kid no_manifest pi
    context 100%u64 (Some unknown) = Ok (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_StalePolicy).
Proof. vm_compute. reflexivity. Qed.
Example the_model_refuses_it_as_invalid :
  GateA.gate_a params (env no_manifest pi [] [] context 100%u64) u =
    W2Types.UnitW W2Types.invalid_policy.
Proof. vm_compute. reflexivity. Qed.

Lemma premises : gate_premises graphemes yes params 4%u64 kid no_manifest.
Proof.
  split; [exact (fun _ _ _ _ _ => eq_refl)|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _ []|reflexivity].
Qed.

Theorem refuted : ~ U1.
Proof.
  intro U1. destruct (U1 _ graphemes yes params 4%u64 kid no_manifest pi context 100%u64
    (Some unknown) premises) as (r & Model & R).
  specialize (R _ (le_n _)). rewrite it_is_refused_as_stale in R. injection R as <-.
  specialize (Model [] [] u eq_refl). rewrite the_model_refuses_it_as_invalid in Model.
  discriminate Model.
Qed.
Print Assumptions refuted.

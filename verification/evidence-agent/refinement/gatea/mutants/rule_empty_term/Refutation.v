(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: the term of a rule may be empty. A rule in force from 60 until 60 is accepted. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types PolicyAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

Definition pi : policy_Policy_t := policy (vec [rule 60%u64]).
Definition s : Types.Scheme := Types.mkScheme 32.

Example the_rule_is_accepted : gate_valid_policy (2 + 2 * policy_size pi) pi = Ok true.
Proof. vm_compute. reflexivity. Qed.
Example the_model_refuses_it : PolicyAlg.wf_policy s (absP pi) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Gat1.
Proof.
  intro Gat1. specialize (Gat1 s pi eq_refl _ (le_n _)).
  rewrite the_rule_is_accepted, the_model_refuses_it in Gat1. discriminate Gat1.
Qed.
Print Assumptions refuted.

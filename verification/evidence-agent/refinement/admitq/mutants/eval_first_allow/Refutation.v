(* SPDX-License-Identifier: MPL-2.0 *)
(* W13, mutant: eval answers Allow at the first Allow in force. A Deny in force after it in the
   list is not seen. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

Definition pi : policy_Policy_t :=
  policy (vec [rule Policy_Effect_Allow; rule Policy_Effect_Deny]) (vec []) (vec []).

Example the_deny_after_the_allow_is_not_seen :
  policy_eval (S (policy_size pi)) pi citation = Ok Policy_PolicyDecision_Allow.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Pol2.
Proof.
  intro Pol2. destruct (Pol2 pi citation) as (d & Model & R). specialize (R _ (le_n _)).
  rewrite the_deny_after_the_allow_is_not_seen in R. injection R as <-.
  vm_compute in Model. discriminate Model.
Qed.
Print Assumptions refuted.

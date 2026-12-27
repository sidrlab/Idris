(* SPDX-License-Identifier: MPL-2.0 *)
(* W14, mutant: the deadline leaves out the revocation of the basis of a rule. The basis is
   revoked at 60, and the deadline is the end of the rule, 90. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

Definition pi : policy_Policy_t :=
  policy (vec [rule Policy_Effect_Allow]) (vec [(1%u64, 60%u64)]) (vec []).
Definition used : slice idris_core_AnchorId_t := alloc_vec_Vec_deref (vec []).

Example the_deadline_is_after_the_revocation :
  policy_lease_q (S (policy_size pi + 0)) pi citation one used = Ok 90%u64.
Proof. reflexivity. Qed.

Theorem refuted : ~ Pol3.
Proof.
  intro Pol3. destruct (Pol3 pi citation one used (or_intror eq_refl)) as (vu & Model & R).
  specialize (R _ (le_n _)). change (length (slice_to_list used)) with 0 in R.
  rewrite the_deadline_is_after_the_revocation in R. injection R as <-.
  vm_compute in Model. discriminate Model.
Qed.
Print Assumptions refuted.

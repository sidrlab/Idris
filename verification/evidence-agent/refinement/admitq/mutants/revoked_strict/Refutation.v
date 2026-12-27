(* SPDX-License-Identifier: MPL-2.0 *)
(* W14, mutant: a revocation holds after its moment, not from it on. What is revoked at 50 is
   not revoked at 50. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

Definition revocations : slice (idris_core_BasisId_t * idris_core_Time_t) :=
  alloc_vec_Vec_deref (vec [(1%u64, 50%u64)]).

Example a_revocation_does_not_hold_at_its_moment :
  policy_revoked idris_core_BasisId_Insts_CoreCmpPartialEqBasisId 2 revocations 1%u64 50%u64 =
    Ok false.
Proof. reflexivity. Qed.

Theorem refuted : ~ Pol1.
Proof.
  intros [RevB _]. specialize (RevB 2 revocations 1%u64 50%u64 (le_n _)).
  rewrite a_revocation_does_not_hold_at_its_moment in RevB. vm_compute in RevB. discriminate RevB.
Qed.
Print Assumptions refuted.

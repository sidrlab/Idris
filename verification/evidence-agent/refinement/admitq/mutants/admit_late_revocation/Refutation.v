(* SPDX-License-Identifier: MPL-2.0 *)
(* W14, mutant: the revocation of the entry is checked after QS2. An empty span of a revoked
   entry is bad_span, where the model names the revocation. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types W2Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

(* The entry one is revoked at 50, and the request is made at 50. *)
Definition m : manifest_Manifest_t := manifest (vec [entry 0%u64 (vec []) (text [65]) (vec [])]) (vec []).
Definition pi : policy_Policy_t := policy (vec []) (vec []) (vec [(one, 50%u64)]).
Definition c : admit_RequestContext_t := {|
  admit_RequestContext_subj := 1%u64;
  admit_RequestContext_ter := 1%u64;
  admit_RequestContext_pur := 1%u64;
  admit_RequestContext_loc := 1%u64;
  admit_RequestContext_sel := None;
|}.
Definition s : admit_QuoteItem_t := {|
  admit_QuoteItem_pid := 1%u64;
  admit_QuoteItem_ev := one;
  admit_QuoteItem_off := 0%u64;
  admit_QuoteItem_len := 0%u64;
  admit_QuoteItem_preq := None;
|}.

(* Every position is a boundary; the digest of every manifest is one. *)
Definition p : W2Types.GateParams := W2Types.mkGateParams (Types.mkScheme 1) 1
  (fun _ _ _ _ => Some true) (fun _ => None) (fun _ => None) (fun _ => None)
  (fun _ => absDigest one).
Definition graphemes : boundary_Graphemes_t unit := {|
  boundary_Graphemes_t_boundary := fun _ _ _ _ _ => Ok (Some true);
|}.

Example the_span_is_refused_before_the_revocation :
  admit_admit_q graphemes (enough_admit m pi) tt one m pi c 50%u64 s =
    Ok (Core_result_Result_Err Admit_QuoteRefusal_BadSpan).
Proof. vm_compute. reflexivity. Qed.
Example the_model_names_the_revocation :
  model_answer p m pi c 50%u64 s = W2Types.DW W2Types.evidence_revoked.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ A2.
Proof.
  intro A2. destruct (A2 _ graphemes tt p _ _ _ _ _ _ _ _ (fun _ _ _ _ _ => eq_refl) eq_refl
    the_span_is_refused_before_the_revocation) as [Model _].
  rewrite the_model_names_the_revocation in Model. discriminate Model.
  intros [_ [[q D]|D]]; rewrite the_model_names_the_revocation in D; discriminate D.
Qed.
Print Assumptions refuted.

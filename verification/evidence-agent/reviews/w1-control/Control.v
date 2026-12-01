(* Independent control: no import of candidate review examples. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec ManifestSpec ManifestAlg ManifestRefl
  PolicyTypes PolicySpec PolicyAlg PolicyRefl.
Import ListNotations.
Definition req (x : RevId) (t : Time) := mkReq (mkId 0) x citation (mkId 0) (mkId 0) None t.
Definition rule (n b : nat) (e : Effect) (x : Pat RevId) :=
  mkRule (mkId n) e Any x Any Any citation Any (mkId b) 1 9.
Definition policy rs bs os := mkPolicy (mkId 0) 1 9 rs bs os [] [] [].
Definition r1 := rule 1 1 AllowRule Any.
Definition r2 := rule 2 2 AllowRule Any.
Definition r3 := rule 3 1 DenyRule Any.
Definition x : RevId := mkId 4.
Example live_beats_revoked_allow :
 eval (policy [r1;r2] [(mkId 1,2)] []) (req x 2) = Allow.
Proof. reflexivity. Qed.
Example all_allow_revoked :
 eval (policy [r1;r2] [(mkId 1,2);(mkId 2,2)] []) (req x 2) = Deny Revoked.
Proof. reflexivity. Qed.
Example deny_survives_basis_revocation :
 eval (policy [r1;r2;r3] [(mkId 1,2)] []) (req x 2) = Deny RuleDenied.
Proof. reflexivity. Qed.
Example object_revocation_precedes_deny :
 eval (policy [r1;r2;r3] [(mkId 1,2)] [(x,2)]) (req x 2) = Deny Revoked.
Proof. reflexivity. Qed.
Example inactive_revoked_allow_unknown :
 eval (policy [r1] [(mkId 1,2)] []) (req x 9) = Unknown.
Proof. reflexivity. Qed.
Example empty_oneof_not_any :
 eval (policy [rule 1 1 AllowRule (OneOf [])] [] []) (req x 2) = Unknown.
Proof. reflexivity. Qed.
Example duplicate_pattern_membership :
 eval (policy [rule 1 1 AllowRule (OneOf [x;x])] [] []) (req x 2) = Allow.
Proof. reflexivity. Qed.
Example narrow_policy_good :
 wf_policy (mkScheme 1) (policy [rule 1 1 AllowRule (OneOf [mkId 255])] [] []) = true.
Proof. vm_compute. reflexivity. Qed.
Example narrow_policy_bad :
 wf_policy (mkScheme 1) (policy [rule 1 1 AllowRule (OneOf [mkId 256])] [] []) = false.
Proof. vm_compute. reflexivity. Qed.
Example zero_width_only_zero :
 bounded_patb (dig_b (mkScheme 0)) (OneOf [mkId 0 : RevId]) = true /\
 bounded_patb (dig_b (mkScheme 0)) (OneOf [mkId 1 : RevId]) = false.
Proof. split; reflexivity. Qed.
Fail Check (rule 1 1 AllowRule (OneOf [mkId 4 : SubjId])).
Fail Check (mkAuthEntry (mkId 0) (mkId 0) (mkId 0) (OneOf [mkId 0 : RevId]) 1 9 None).
(* Declarative truth of the witness does not depend on evaluator or reflection. *)
Lemma deny_witness : EvalResult (policy [r3] [] []) (req x 2) (Deny RuleDenied).
Proof.
  split.
  - intros [theta [H _]]. inversion H.
  - exists r3. unfold LiveDeny, matches, m, mo, active, policy, r3, rule, req.
    simpl. repeat split; auto; lia.
Qed.
Theorem outcome_exists_unique : forall p q, exists d, EvalResult p q d /\
  forall d', EvalResult p q d' -> d' = d.
Proof.
  intros p q. exists (eval p q). split.
  - apply eval_result_ref. reflexivity.
  - intros d' H. symmetry. now apply eval_result_ref.
Qed.
(* Direct symbolic distinction, independently of the candidate witness. *)
Lemma singleton_selects_exactly : forall (a b : RevId),
  m (OneOf [a]) b <-> a = b.
Proof. intros; simpl; tauto. Qed.
Print Assumptions deny_witness.
Print Assumptions outcome_exists_unique.
Print Assumptions singleton_selects_exactly.

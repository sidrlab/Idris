From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg PolicyRefl.
Import ListNotations.
Definition rq_example t := mkReq (mkId 1) (mkId 2) citation (mkId 3) (mkId 4) None t.
Definition allow_rule n b f u := mkRule (mkId n) AllowRule Any Any Any Any citation Any (mkId b) f u.
Definition deny_rule n b f u := mkRule (mkId n) DenyRule Any Any Any Any citation Any (mkId b) f u.
Definition sample_policy rs bs os es ars :=
  mkPolicy (mkId 1) 10 20 rs bs os es ars [].
Example deny_overrides_revoked_basis :
  eval (sample_policy [allow_rule 1 1 10 30; deny_rule 2 2 10 30] [(mkId 2,10)] [] [] []) (rq_example 11) = Deny RuleDenied.
Proof. reflexivity. Qed.
Example other_allow_survives_basis_revocation :
  eval (sample_policy [allow_rule 1 1 10 30; allow_rule 2 2 10 30] [(mkId 1,10)] [] [] []) (rq_example 11) = Allow.
Proof. reflexivity. Qed.
Example only_allow_revoked :
  eval (sample_policy [allow_rule 1 1 10 30] [(mkId 1,10)] [] [] []) (rq_example 11) = Deny Revoked.
Proof. reflexivity. Qed.
Example object_revocation_priority :
  eval (sample_policy [allow_rule 1 1 10 30; deny_rule 2 2 10 30] [] [(mkId 2,10)] [] []) (rq_example 11) = Deny Revoked.
Proof. reflexivity. Qed.
Example provider_none_not_specific :
  mob (OneOf [mkId 1]) None = false.
Proof. reflexivity. Qed.
Example expiry_is_exclusive :
  fresh (sample_policy [] [] [] [] []) 30 = false.
Proof. reflexivity. Qed.
Example future_policy_not_fresh :
  fresh (sample_policy [] [] [] [] []) 9 = false.
Proof. reflexivity. Qed.
Example expiry_at_next_change :
  lease (sample_policy [allow_rule 1 1 10 30; deny_rule 2 2 15 20] [] [] [] []) (rq_example 11) = 15.
Proof. reflexivity. Qed.
Example leaseQ_anchor_selection :
  leaseQ (sample_policy [] [] [] [(mkId 1,19)] [(mkId 9,12);(mkId 8,17)]) (rq_example 11) (mkId 1) [mkId 8] = 17.
Proof. reflexivity. Qed.
Example leaseQ_no_selected_anchor :
  leaseQ (sample_policy [] [] [] [(mkId 1,19)] [(mkId 9,12)]) (rq_example 11) (mkId 1) [] = 19.
Proof. reflexivity. Qed.

Example stable_before_expiry :
  eval (sample_policy [allow_rule 1 1 10 30; deny_rule 2 2 15 20] [] [] [] []) (rq_example 14) = Allow /\
  lease (sample_policy [allow_rule 1 1 10 30; deny_rule 2 2 15 20] [] [] [] []) (rq_example 14) = 15.
Proof. split; reflexivity. Qed.
Example change_at_expiry :
  eval (sample_policy [allow_rule 1 1 10 30; deny_rule 2 2 15 20] [] [] [] []) (rq_example 15) = Deny RuleDenied.
Proof. reflexivity. Qed.
Example revoked_reason_changes_at_boundary :
  eval (sample_policy [allow_rule 1 1 10 30] [(mkId 1,15)] [] [] []) (rq_example 15) = Deny Revoked.
Proof. reflexivity. Qed.

Example unknown_without_allow :
  eval (sample_policy [] [] [] [] []) (rq_example 11) = Unknown.
Proof. reflexivity. Qed.
Example past_change_is_not_lease :
  lease (sample_policy [allow_rule 1 1 10 30] [(mkId 1,11)] [] [] []) (rq_example 11) = 30.
Proof. reflexivity. Qed.
Example irrelevant_rule_does_not_cut_lease :
  lease (sample_policy [mkRule (mkId 1) DenyRule Any Any Any Any translation Any (mkId 1) 12 15] [] [] [] []) (rq_example 11) = 30.
Proof. reflexivity. Qed.
Example duplicate_rules_rejected :
  wf_policy (mkScheme 1) (sample_policy [allow_rule 1 1 10 30;allow_rule 1 2 10 30] [] [] [] []) = false.
Proof. vm_compute. reflexivity. Qed.
Example empty_rule_interval_rejected :
  wf_policy (mkScheme 1) (sample_policy [allow_rule 1 1 10 10] [] [] [] []) = false.
Proof. vm_compute. reflexivity. Qed.
Example zero_ttl_rejected :
  wf_policy (mkScheme 1) (mkPolicy (mkId 1) 10 0 [] [] [] [] [] []) = false.
Proof. vm_compute. reflexivity. Qed.
Example auth_semantics_not_checked_in_E0a :
  wf_policy (mkScheme 1) (mkPolicy (mkId 1) 10 20 [] [] [] [] []
    [mkAuthEntry (mkId 1) (mkId 1) (mkId 1) Any 20 10 None]) = true.
Proof. vm_compute. reflexivity. Qed.
Example digest_width_not_scalar_width :
  wf_policy (mkScheme 1) (mkPolicy (mkId 256) 10 20 [] [] [] [] [] []) = false.
Proof. vm_compute. reflexivity. Qed.

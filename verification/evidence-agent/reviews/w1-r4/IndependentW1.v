(* Independent W1 review. Synthetic only. No import of author examples. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec ManifestSpec ManifestAlg
  BoundarySpec BoundaryAlg BoundaryRefl PolicyTypes PolicySpec PolicyAlg PolicyRefl.
Import ListNotations.

Definition request (obj t : nat) (op : Op) (prv : option ProvId) :=
  mkReq (mkId 1) (mkId obj) op (mkId 2) (mkId 3) prv t.
Definition rr (n b : nat) (e : Effect) (obj : Pat) (op : Op) (prv : Pat)
  (f u : nat) := mkRule (mkId n) e Any obj Any Any op prv (mkId b) f u.
Definition pol rs bs os es ars au :=
  mkPolicy (mkId 1) 10 30 rs bs os es ars au.
Definition cpol := pol
  [rr 1 1 AllowRule Any citation Any 10 40;
   rr 2 2 DenyRule Any citation Any 10 25]
  [(mkId 2, 10)] [(mkId 7, 18)] [] [] [].
Example reason_before_object_revocation :
  eval cpol (request 7 17 citation None) = Deny RuleDenied.
Proof. reflexivity. Qed.
Example reason_at_object_revocation :
  eval cpol (request 7 18 citation None) = Deny Revoked.
Proof. reflexivity. Qed.
Example lease_sees_reason_change :
  lease cpol (request 7 10 citation None) = 18 /\
  lease cpol (request 7 17 citation None) = 18.
Proof. split; reflexivity. Qed.
Example full_stability_on_open_interval :
  Fresh cpol 17 /\
  eval cpol (request 7 17 citation None) = eval cpol (request 7 10 citation None) /\
  lease cpol (request 7 17 citation None) = lease cpol (request 7 10 citation None).
Proof. repeat split; try reflexivity; unfold Fresh, cpol, pol; simpl; lia. Qed.
Definition dpol := pol
  [rr 1 1 AllowRule Any derived_display (OneOf [5]) 10 40;
   rr 2 2 DenyRule Any derived_display (OneOf [6]) 10 40]
  [] [] [] [] [].
Example display_provider_5 : eval dpol (request 7 11 derived_display (Some (mkId 5))) = Allow.
Proof. reflexivity. Qed.
Example display_provider_6 : eval dpol (request 7 11 derived_display (Some (mkId 6))) = Deny RuleDenied.
Proof. reflexivity. Qed.
Example display_absent_provider : eval dpol (request 7 11 derived_display None) = Unknown.
Proof. reflexivity. Qed.
Example display_not_translation : eval dpol (request 7 11 translation (Some (mkId 5))) = Unknown.
Proof. reflexivity. Qed.
Example expired_policy_not_fresh : fresh cpol 40 = false.
Proof. reflexivity. Qed.
Example future_policy_not_fresh : fresh cpol 9 = false.
Proof. reflexivity. Qed.
Definition kpol := pol [] [] [(mkId 8, 12)]
  [(mkId 3, 20);(mkId 4, 11);(mkId 3, 20)]
  [(mkId 5, 17);(mkId 6, 12);(mkId 5, 10)] [].
Example duplicate_and_irrelevant_changes :
  leaseQ kpol (request 7 10 citation None) (mkId 3) [mkId 5;mkId 5] = 17.
Proof. reflexivity. Qed.
Example change_at_now_excluded :
  leaseQ kpol (request 7 17 citation None) (mkId 3) [mkId 5] = 20.
Proof. reflexivity. Qed.
Example no_anchor_selected :
  leaseQ kpol (request 7 10 citation None) (mkId 3) [] = 20.
Proof. reflexivity. Qed.
Example auth_invalid_semantics_not_a_global_failure :
  wf_policy (mkScheme 1) (pol [] [] [] [] []
   [mkAuthEntry (mkId 1) (mkId 1) (mkId 1) (OneOf []) 22 10 (Some 2);
    mkAuthEntry (mkId 1) (mkId 1) (mkId 1) Any 22 10 None]) = true.
Proof. vm_compute. reflexivity. Qed.
Example auth_bad_key_width :
  wf_policy (mkScheme 1) (pol [] [] [] [] []
   [mkAuthEntry (mkId 1) (mkId 256) (mkId 1) Any 10 20 None]) = false.
Proof. vm_compute. reflexivity. Qed.
Example auth_bad_proto_width :
  wf_policy (mkScheme 1) (pol [] [] [] [] []
   [mkAuthEntry (mkId 1) (mkId 1) (mkId 256) Any 10 20 None]) = false.
Proof. vm_compute. reflexivity. Qed.
Example empty_object_pattern :
  eval (pol [rr 1 1 AllowRule (OneOf []) citation Any 10 30] [] [] [] [] [])
    (request 7 10 citation None) = Unknown.
Proof. reflexivity. Qed.

Definition e_left := mkEntry (mkId 1) (mkId 9) (Some 2) (mkId 7)
  0 [97;98] [] [] [1] (mkId 1).
Definition e_right := mkEntry (mkId 2) (mkId 9) (Some 2) (mkId 7)
  1 [98] [] [] [] (mkId 1).
Definition mm := mkManifest 1 [e_left;e_right] [].
Definition conflict : gbw_type := fun w _ _ j =>
  if (length w =? 2) && (j =? 1) then Some true
  else if (length w =? 1) && (j =? 0) then Some false else None.
Definition undecided : gbw_type := fun w _ _ j =>
  if (length w =? 2) && (j =? 1) then Some true else None.
Example cross_window_conflict : wf_K (mkScheme 1) conflict mm = false.
Proof. vm_compute. reflexivity. Qed.
Example cross_window_indeterminacy_valid : wf_K (mkScheme 1) undecided mm = true.
Proof. vm_compute. reflexivity. Qed.
Example yes_does_not_imply_yes_in_other_window :
  bstat undecided e_left 1 = BYes /\ bstat undecided e_right 0 = BUnk.
Proof. split; reflexivity. Qed.
Example no_overrides_att :
  bstat (fun _ _ _ _ => Some false) e_left 1 = BNo.
Proof. reflexivity. Qed.
Example nested_isolates : inline_safeb [8295;8296;97;8297;8297] = true.
Proof. vm_compute. reflexivity. Qed.
Example balanced_but_paragraph : inline_safeb [8294;8233;8297] = false.
Proof. vm_compute. reflexivity. Qed.
Example embedding_not_isolate : bidi_ctrlb [8238] = true.
Proof. vm_compute. reflexivity. Qed.

(* Symbolic, no attempt to construct unary 2^64 in VM. *)
Lemma bounded_oneof_excludes_high : forall xs n,
  bounded_pat (OneOf xs) -> ~ bounded n -> ~ m (OneOf xs) n.
Proof.
  intros xs n H Hn Hin.
  change (bounded (length xs) /\ Forall bounded xs) in H.
  destruct H as [_ Hall].
  rewrite Forall_forall in Hall.
  exact (Hn (Hall n Hin)).
Qed.
Theorem high_pattern_blind : forall p n k,
  bounded_pat p -> ~ bounded n -> ~ bounded k -> (m p n <-> m p k).
Proof.
  intros [|xs] n k H Hn Hk.
  - simpl. tauto.
  - pose proof (bounded_oneof_excludes_high xs n H Hn) as N.
    pose proof (bounded_oneof_excludes_high xs k H Hk) as K.
    tauto.
Qed.
Theorem high_revision_matches_indistinguishable :
  forall r q n k,
  bounded_rule r -> ~ bounded n -> ~ bounded k ->
  (matches r (mkReq (rq_subj q) (mkId n) (rq_op q) (rq_ter q) (rq_pur q) (rq_prv q) (rq_t q)) <->
   matches r (mkReq (rq_subj q) (mkId k) (rq_op q) (rq_ter q) (rq_pur q) (rq_prv q) (rq_t q))).
Proof.
  intros r q n k H Hn Hk.
  destruct H as [_ [_ [Hp _]]].
  pose proof (high_pattern_blind (rule_obj r) n k Hp Hn Hk) as E.
  unfold matches. cbn [rq_subj rq_obj rq_op rq_ter rq_pur rq_prv id_nat].
  tauto.
Qed.
Print Assumptions high_pattern_blind.
Print Assumptions high_revision_matches_indistinguishable.

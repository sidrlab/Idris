(* Independent W1 review. Synthetic only. No import of author examples. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec TextAlg ManifestSpec ManifestAlg ManifestRefl
  BoundarySpec BoundaryAlg BoundaryRefl PolicyTypes PolicySpec PolicyAlg PolicyRefl.
Import ListNotations.

Definition request (obj t : nat) (op : Op) (prv : option ProvId) :=
  mkReq (mkId 1) (mkId obj) op (mkId 2) (mkId 3) prv t.
Definition rr (n b : nat) (e : Effect) (obj : Pat RevId) (op : Op) (prv : Pat ProvId)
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
  [rr 1 1 AllowRule Any derived_display (OneOf [mkId 5]) 10 40;
   rr 2 2 DenyRule Any derived_display (OneOf [mkId 6]) 10 40]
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

(* New typed contract; old r4 symbolic counterexamples archived byte-identically. *)
Local Opaque bounded_width bounded bounded_digest.
Lemma small_one_bounded : bounded 1.
Proof. apply num_b_ref. vm_compute. reflexivity. Qed.
Theorem typed_revision_separation : forall s (x y : RevId),
  bounded_digest s (id_nat x) -> bounded_digest s (id_nat y) -> x <> y ->
  bounded_pat (bounded_digest s) (OneOf [x]) /\
  m (OneOf [x]) x /\ ~ m (OneOf [x]) y.
Proof.
  intros s x y Hx Hy Hne. cbn [bounded_pat bounded_list m].
  split.
  - split; [exact small_one_bounded|constructor; [exact Hx|constructor]].
  - split; [now left|intros [E|F]; [congruence|contradiction]].
Qed.
Theorem typed_revision_boolean : forall s (x y : RevId),
  bounded_digest s (id_nat x) -> bounded_digest s (id_nat y) -> x <> y ->
  bounded_patb (dig_b s) (OneOf [x]) = true /\
  mb (OneOf [x]) x = true /\ mb (OneOf [x]) y = false.
Proof.
  intros s x y Hx Hy Hne.
  destruct (typed_revision_separation s x y Hx Hy Hne) as [Hb [Hm Hn]].
  split; [now apply digest_pat_ref|]. split; [now apply mb_ref|].
  apply (false_ref _ _ (mb_ref RevTag (OneOf [x]) y)). exact Hn.
Qed.
Definition selected_rule (x : RevId) :=
  mkRule (mkId 1) AllowRule Any (OneOf [x]) Any Any citation Any (mkId 1) 10 30.
Definition selected_policy (x : RevId) :=
  mkPolicy (mkId 0) 10 30 [selected_rule x] [] [] [] [] [].
Definition selected_request (x : RevId) := mkReq (mkId 1) x citation (mkId 2) (mkId 3) None 11.
Lemma width_zero_b : forall w, bounded_widthb w 0 = true.
Proof. induction w; simpl; auto. Qed.
Lemma selected_eval : forall x y,
  eval (selected_policy x) (selected_request y) =
  if mb (OneOf [x]) y then Allow else Unknown.
Proof.
  intros x y.
  change ((if (((mb (OneOf [x]) y && true) && true) && true) || false then Allow
    else if (((mb (OneOf [x]) y && true) && true) && false) || false then Deny Revoked
    else Unknown) = (if mb (OneOf [x]) y then Allow else Unknown)).
  destruct (mb (OneOf [x]) y); reflexivity.
Qed.
Theorem typed_revision_policy : forall s (x y : RevId),
  bounded_digest s (id_nat x) -> bounded_digest s (id_nat y) -> x <> y ->
  WF_Policy s (selected_policy x) /\
  eval (selected_policy x) (selected_request x) = Allow /\
  eval (selected_policy x) (selected_request y) = Unknown.
Proof.
  intros s x y Hx Hy Hne.
  destruct (typed_revision_boolean s x y Hx Hy Hne) as [Hb [Hm Hn]].
  assert (Hr : bounded_ruleb s (selected_rule x) = true).
  { unfold selected_rule, bounded_ruleb.
    cbn [rid rule_subj rule_obj rule_ter rule_pur rule_prv rule_basis rule_from rule_until id_nat].
    rewrite Hb. vm_compute. reflexivity. }
  assert (Hz : dig_b s 0 = true) by (unfold dig_b; apply width_zero_b).
  split.
  - apply L5_4.
    change (((dig_b s 0 && ((bounded_ruleb s (selected_rule x) && true) && true)) && true) = true).
    rewrite Hz, Hr. reflexivity.
  - split; rewrite selected_eval.
    + rewrite Hm. reflexivity.
    + rewrite Hn. reflexivity.
Qed.
Example object_uses_digest_width_not_scalar :
  bounded_patb (dig_b (mkScheme 1)) (OneOf [mkId 256 : RevId]) = false.
Proof. vm_compute. reflexivity. Qed.
Example object_exactly_at_digest_maximum :
  bounded_patb (dig_b (mkScheme 1)) (OneOf [mkId 255 : RevId]) = true.
Proof. vm_compute. reflexivity. Qed.
Fail Check (mkRule (mkId 1) AllowRule Any (OneOf [mkId 1 : ProvId])
  Any Any citation Any (mkId 1) 10 20).
Print Assumptions typed_revision_separation.
Print Assumptions typed_revision_boolean.
Print Assumptions typed_revision_policy.

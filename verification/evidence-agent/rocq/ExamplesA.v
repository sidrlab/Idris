(* Synthetic regressions for A1-r5 §§3.5, 6–10. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types W2Types PolicyTypes PolicyAlg ManifestSpec ManifestAlg
  GenericSpec OrderInstances PageSpec PageAlg PageRefl SegAlg InputAlg GateA TextSpec.
Import ListNotations.

Definition one_schema := mkScheme 1.
Definition qid : PropId := mkId 1.
Definition tid : PropId := mkId 2.
Definition xid : PropId := mkId 3.
Definition test_rev : RevId := mkId 3.
Definition test_fac : FacId := mkId 4.
Definition test_provider : ProvId := mkId 6.
Definition byte1 : Byte := mkByte 1 eq_refl.
Definition ctx := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) (Some test_rev).
Definition source := [1576; 1614; 1578; 1587].
Definition entry := mkEntry (mkId 2) test_rev (Some 7) (mkId 7) 3 source [] [] [] (mkId 9).
Definition anchor (id start len pg : nat) (status : AnchorStatus) :=
  mkAnchor (mkId id) test_rev start len test_fac (mkId pg) [] status (mkBasis 0 None (mkId 9)).
Definition left_anchor := anchor 2 3 2 12 verified.
Definition right_anchor := anchor 1 5 2 14 verified.
Definition conflicting := anchor 3 4 2 99 verified.
Definition snapshot aa := mkManifest 1 [entry] aa.
Definition manifest := snapshot [left_anchor; right_anchor].

Definition page_request := Some (mkPageRequest test_fac false).
Definition quote_item preq := SQ qid (eid entry) 0 4 preq.
Definition translation_item := ST tid qid.
Definition unknown_item := SX xid 99 [byte1].
Definition skeleton := mkSk (mkId 7) [quote_item page_request; translation_item; unknown_item].
Definition translated := [mkSeg 0 2 [97]; mkSeg 2 2 [98]].
Definition all_boundaries : gbw_type := fun _ _ _ _ => Some true.
Definition decode_payload (bs : Bytes) : option TP :=
  match bs with [] => Some (mkTP (mkId 9) (mkId 4)) | _ => None end.
Definition params gbw sk parse := mkGateParams one_schema 3 gbw
  (fun bs => match bs with [] => Some sk | _ => None end)
  decode_payload parse (fun _ => mkId 5).
Definition provider_parse (bs : Bytes) : option (list Seg) :=
  match bs with [_] => Some translated | _ => None end.
Definition p0 := params all_boundaries skeleton provider_parse.
Definition body : Payload := [(tid, [])].
Definition assume_allow id op provider until :=
  mkRule (mkId id) AllowRule Any (OneOf [test_rev]) Any Any op provider (mkId id) 0 until.
Definition assume_deny id op provider until :=
  mkRule (mkId id) DenyRule Any (OneOf [test_rev]) Any Any op provider (mkId id) 0 until.
Definition cite := assume_allow 1 citation Any 28.
Definition trans := assume_allow 2 translation Any 19.
Definition display := assume_allow 3 derived_display (OneOf [test_provider]) 14.
Definition new_policy rules := mkPolicy (mkId 2) 8 30 rules [] [] [] [] [].
Definition current := new_policy [cite; trans; display].
Definition old_policy := mkPolicy (mkId 1) 4 5
  [assume_allow 1 external_model (OneOf [test_provider]) 9] [] [] [] [] [].
Definition record (op : Op) (off : nat) (lang : Lang) (top : Time) (response : Bytes)
  (provider : ProvId) :=
  mkPepRecord (mkId 9) op (c_subj ctx) test_rev (c_ter ctx) (c_pur ctx)
    off 4 lang (Some (mkId 13)) provider (mkId 7) (mkId 21) response top (mkId 1).
Definition record0 := record external_model 3 (mkId 4) 8 [byte1] test_provider.
Definition env m pi h o := mkEnv m pi h o ctx 10.
Definition run p m pi h o pl := gate_a p (env m pi h o) (mkRawUnit [] pl).
Definition with_t p pi h o pl := run p manifest pi h o pl.

Definition quote0 pg vu :=
  mkQuote qid source (eid entry) 0 4 test_rev (eobj entry) (orig entry)
    3 (mkId 5) (mkId 2) pg vu.
Definition verified0 := Verified test_fac [mkId 12; mkId 14] [mkId 1; mkId 2].
Definition trans0 provider vu :=
  mkTrans tid qid test_rev 3 4 (mkId 4) translated Unreviewed
    (mkId 9) provider (mkId 7) (Some (mkId 13)) vu.
Definition result q tr :=
  UnitOk (mkHeader (mkId 7) (mkId 5) (mkId 2) ctx 10)
    [mkItem qid KQ q; mkItem tid (KT qid) tr; mkItem xid (KX 99) (DW unsupported_type)].
Definition ok_quote := DQ (quote0 verified0 28).
Definition fails_t reason := result ok_quote (DW reason).

Compute (run p0 manifest current [old_policy] [record0] body).
Example assembled_exact_output :
  with_t p0 current [old_policy] [record0] body =
  result ok_quote (DT (trans0 test_provider 14)).
Proof. vm_compute. reflexivity. Qed.

(* P-12, P-02, P-03, P-10, and a zero-length interval outside the gate. *)
Example duplicate_anchor_without_K1 :
  cover (snapshot [left_anchor; left_anchor]) current 10 test_rev test_fac 3 2 =
  Some ([mkId 12], [mkId 2]).
Proof. vm_compute. reflexivity. Qed.
Example duplicate_anchor_canonical :
  CanonSet (order_lt (IdOrder AnchorTag)) [mkId 2]
    (UsedSet (snapshot [left_anchor; left_anchor]) current 10 test_rev test_fac 3 2).
Proof. apply (proj2 (proj2 (proj2 (proj1 (L10_2_some _ _ _ _ _ _ _ _ _) duplicate_anchor_without_K1)))). Qed.
Example duplicate_anchor_rejected_at_gate :
  run p0 (snapshot [left_anchor; left_anchor]) current [old_policy] [record0] body =
  UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.
Example page_conflict_and_gap :
  cover (snapshot [left_anchor; right_anchor; conflicting]) current 10 test_rev test_fac 3 4 = None /\
  cover (snapshot [left_anchor]) current 10 test_rev test_fac 3 4 = None.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example empty_span_inside_anchor :
  cover manifest current 10 test_rev test_fac 4 0 = Some ([], []).
Proof. vm_compute. reflexivity. Qed.
Example empty_anchor_inside_span :
  cover (snapshot [left_anchor; anchor 6 4 0 99 verified]) current 10 test_rev test_fac 3 2 =
  Some ([mkId 12], [mkId 2]).
Proof. vm_compute. reflexivity. Qed.
Example candidate_anchor_ignored :
  cover (snapshot [left_anchor; right_anchor; anchor 3 4 2 99 candidate])
    current 10 test_rev test_fac 3 4 = Some ([mkId 12; mkId 14], [mkId 1; mkId 2]).
Proof. vm_compute. reflexivity. Qed.
Example nonadjacent_repeat_preserved :
  cover (snapshot [anchor 1 3 1 10 verified; anchor 2 4 1 11 verified; anchor 3 5 2 10 verified])
    current 10 test_rev test_fac 3 4 = Some ([mkId 10; mkId 11; mkId 10], [mkId 1; mkId 2; mkId 3]).
Proof. vm_compute. reflexivity. Qed.
Definition anchor_revocation id time :=
  mkPolicy (mkId 2) 8 30 [cite; trans; display] [] [] [] [(mkId id, time)] [].
Example conflict_recovers_at_anchor_revocation :
  cover (snapshot [left_anchor; right_anchor; conflicting]) (anchor_revocation 3 10)
    10 test_rev test_fac 3 4 = Some ([mkId 12; mkId 14], [mkId 1; mkId 2]).
Proof. vm_compute. reflexivity. Qed.
Example anchor_lease_applies_to_fallback :
  let m := snapshot [left_anchor; right_anchor; conflicting] in
  let pi := anchor_revocation 3 11 in
  admitQ p0 m pi ctx 10 qid (eid entry) 0 4 (Some (mkPageRequest test_fac true)) =
    DQ (quote0 (TextOnly test_fac) 11).
Proof. vm_compute. reflexivity. Qed.
Example future_anchor_shortens_verified_lease :
  admitQ p0 manifest (anchor_revocation 2 11) ctx 10 qid (eid entry) 0 4 page_request =
    DQ (quote0 verified0 11).
Proof. vm_compute. reflexivity. Qed.
Example no_page_claim_uses_no_anchors :
  admitQ p0 manifest (anchor_revocation 2 11) ctx 10 qid (eid entry) 0 4 None =
    DQ (quote0 NoClaim 28).
Proof. vm_compute. reflexivity. Qed.
Example without_fallback_only_quote_and_basis_are_withheld :
  run p0 (snapshot [left_anchor; right_anchor; conflicting]) current [old_policy] [record0] body =
    result (DW unverified_page) (DW missing_basis).
Proof. vm_compute. reflexivity. Qed.

(* G1–G6 and priority between simultaneous whole-unit failures. *)
Example malformed_skeleton_precedes_snapshot :
  gate_a p0 (env (snapshot [left_anchor; left_anchor]) current [] []) (mkRawUnit [byte1] []) =
  UnitW malformed_unit.
Proof. vm_compute. reflexivity. Qed.
Example bad_snapshot_precedes_bad_policy :
  run p0 (snapshot [left_anchor; left_anchor]) (new_policy [cite; cite]) [] [] [] =
  UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.
Example bad_policy_precedes_stale :
  gate_a p0 (mkEnv manifest (new_policy [cite; cite]) [] [] ctx 38) (mkRawUnit [] []) =
  UnitW invalid_policy.
Proof. vm_compute. reflexivity. Qed.
Example stale_at_exclusive_end :
  gate_a p0 (mkEnv manifest current [] [] ctx 38) (mkRawUnit [] []) = UnitW stale_policy.
Proof. vm_compute. reflexivity. Qed.
Example context_refuses_digest_at_width_limit :
  let c := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) (Some (mkId 256)) in
  gate_a p0 (mkEnv manifest current [] [] c 10) (mkRawUnit [] []) = UnitW invalid_context.
Proof. vm_compute. reflexivity. Qed.
Example forward_reference_invalid :
  let sk := mkSk (mkId 7) [translation_item; quote_item page_request] in
  with_t (params all_boundaries sk provider_parse) current [old_policy] [record0] body = UnitW invalid_unit.
Proof. vm_compute. reflexivity. Qed.
Example duplicated_pid_invalid :
  let sk := mkSk (mkId 7) [quote_item None; ST qid qid] in
  with_t (params all_boundaries sk provider_parse) current [] [] [] = UnitW invalid_unit.
Proof. vm_compute. reflexivity. Qed.
Example unrelated_earlier_item_is_not_a_quote :
  wf_unit one_schema 3 (mkSk (mkId 7) [SX qid 99 []; translation_item]) = false.
Proof. vm_compute. reflexivity. Qed.
Example empty_skeleton_with_zero_limit_allowed :
  wf_unit one_schema 0 (mkSk (mkId 7) []) = true.
Proof. vm_compute. reflexivity. Qed.
Example skeleton_rejects_one_past_nmax :
  wf_unit one_schema 2 skeleton = false.
Proof. vm_compute. reflexivity. Qed.

(* QS refusals, including a definitive boundary denial paired with unknown. *)
Example missing_entry_precedes_bad_span :
  admitQ p0 manifest current ctx 10 qid (mkId 40) 99 0 None = DW missing_entry.
Proof. vm_compute. reflexivity. Qed.
Example entry_revocation_precedes_bad_span :
  let pi := mkPolicy (mkId 2) 8 30 [cite] [] [] [(eid entry, 10)] [] [] in
  admitQ p0 manifest pi ctx 10 qid (eid entry) 99 0 None = DW evidence_revoked.
Proof. vm_compute. reflexivity. Qed.
Example zero_and_out_of_range_span :
  admitQ p0 manifest current ctx 10 qid (eid entry) 0 0 None = DW bad_span /\
  admitQ p0 manifest current ctx 10 qid (eid entry) 2 3 None = DW bad_span.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition no_at_four : gbw_type := fun _ _ _ i => if i =? 4 then Some false else None.
Example no_boundary_wins_over_unknown :
  admitQ (params no_at_four skeleton provider_parse)
    manifest current ctx 10 qid (eid entry) 0 4 None = DW bad_span.
Proof. vm_compute. reflexivity. Qed.
Example unknown_boundary_without_attestation :
  admitQ (params (fun _ _ _ _ => None) skeleton provider_parse)
    manifest current ctx 10 qid (eid entry) 0 4 None = DW unverified_boundary.
Proof. vm_compute. reflexivity. Qed.
Example selected_revision_precedes_permissions :
  let c := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) (Some (mkId 42)) in
  admitQ p0 manifest (new_policy []) c 10 qid (eid entry) 0 4 None = DW context_mismatch.
Proof. vm_compute. reflexivity. Qed.
Example quote_rule_denied_vs_unknown :
  admitQ p0 manifest (new_policy [assume_deny 4 citation Any 19])
    ctx 10 qid (eid entry) 0 4 None = DW permission_denied /\
  admitQ p0 manifest (new_policy []) ctx 10 qid (eid entry) 0 4 None = DW permission_unknown.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example revoked_basis_outranks_unknown :
  let pi := mkPolicy (mkId 2) 8 30 [cite] [(mkId 1, 10)] [] [] [] [] in
  admitQ p0 manifest pi ctx 10 qid (eid entry) 0 4 None = DW permission_revoked.
Proof. vm_compute. reflexivity. Qed.

(* TS1–TS6. Refusals with the same Q, including exact duplicate rows. *)
Example absent_basis_precedes_ambiguous_payload :
  with_t p0 (new_policy []) [] [] (body ++ body) =
  result (DW permission_unknown) (DW missing_basis).
Proof. vm_compute. reflexivity. Qed.
Example missing_payload : with_t p0 current [] [] [] = fails_t missing_payload.
Proof. vm_compute. reflexivity. Qed.
Example ambiguous_payload_precedes_decode :
  with_t p0 current [] [] [(tid,[byte1]); (tid,[byte1])] = fails_t ambiguous_payload.
Proof. vm_compute. reflexivity. Qed.
Example malformed_payload_precedes_missing_record :
  with_t p0 current [] [] [(tid,[byte1])] = fails_t malformed_payload.
Proof. vm_compute. reflexivity. Qed.
Example missing_record : with_t p0 current [] [] body = fails_t missing_record.
Proof. vm_compute. reflexivity. Qed.
Example ambiguous_record_precedes_binding :
  with_t p0 current [] [record0; record0] body = fails_t ambiguous_record.
Proof. vm_compute. reflexivity. Qed.
Example language_mismatch_precedes_history :
  let r := record external_model 3 (mkId 5) 8 [byte1] test_provider in
  with_t p0 current [] [r] body = fails_t record_mismatch.
Proof. vm_compute. reflexivity. Qed.
Example wrong_range_operation_and_future_decide :
  with_t p0 current [old_policy] [record external_model 4 (mkId 4) 8 [byte1] test_provider] body =
    fails_t record_mismatch /\
  with_t p0 current [old_policy] [record translation 3 (mkId 4) 8 [byte1] test_provider] body =
    fails_t record_mismatch /\
  with_t p0 current [old_policy] [record external_model 3 (mkId 4) 11 [byte1] test_provider] body =
    fails_t record_mismatch.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example duplicate_policy_invalid_even_when_identical :
  with_t p0 current [old_policy; old_policy] [record0] body = fails_t invalid_record.
Proof. vm_compute. reflexivity. Qed.
Example stale_at_decide_and_history_missing :
  with_t p0 current [old_policy] [record external_model 3 (mkId 4) 9 [byte1] test_provider] body =
    fails_t invalid_record /\
  with_t p0 current [] [record0] body = fails_t invalid_record.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example wrong_provider_at_decide :
  with_t p0 current [old_policy] [record external_model 3 (mkId 4) 8 [byte1] (mkId 8)] body =
    fails_t invalid_record.
Proof. vm_compute. reflexivity. Qed.
Example malformed_observed_response :
  with_t p0 current [old_policy] [record external_model 3 (mkId 4) 8 [] test_provider] body =
    fails_t malformed_response.
Proof. vm_compute. reflexivity. Qed.

(* TS7 (including B-20), and the two ordered TS8 release decisions. *)
Definition run_segments gs :=
  with_t (params all_boundaries skeleton (fun _ => Some gs)) current [old_policy] [record0] body.
Example gap_overlap_outside_reversed_and_empty_partitions :
  part [mkSeg 0 1 [97]; mkSeg 2 2 [98]] 4 = false /\
  part [mkSeg 0 3 [97]; mkSeg 2 2 [98]] 4 = false /\
  part [mkSeg 0 5 [97]] 4 = false /\
  part [mkSeg 2 2 [98]; mkSeg 0 2 [97]] 4 = false /\
  part [mkSeg 0 0 [97]; mkSeg 0 4 [98]] 4 = false /\
  part [] 0 = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example invalid_target_and_empty_target_and_bidi :
  run_segments [mkSeg 0 4 []] = fails_t bad_segmentation /\
  run_segments [mkSeg 0 4 [55296]] = fails_t bad_segmentation /\
  run_segments [mkSeg 0 4 [8294; 97; 8297]] = fails_t bad_segmentation.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition cluster_oracle : gbw_type := fun _ _ _ i => Some (negb (i =? 1)).
Example internal_segment_cluster_split_preserves_quote :
  let p := params cluster_oracle skeleton (fun _ => Some [mkSeg 0 1 [97]; mkSeg 1 3 [98]]) in
  with_t p current [old_policy] [record0] body = fails_t bad_segmentation.
Proof. vm_compute. reflexivity. Qed.
Example provider_denial_and_missing_derived_display :
  let deny_display := assume_deny 4 derived_display (OneOf [test_provider]) 19 in
  with_t p0 (new_policy [cite; trans; display; deny_display]) [old_policy] [record0] body =
    fails_t permission_denied /\
  with_t p0 (new_policy [cite; trans]) [old_policy] [record0] body =
    fails_t permission_unknown.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example translation_first_when_both_rights_fail :
  let deny_display := assume_deny 4 derived_display (OneOf [test_provider]) 19 in
  with_t p0 (new_policy [cite; deny_display]) [old_policy] [record0] body =
    fails_t permission_unknown.
Proof. vm_compute. reflexivity. Qed.
Example translation_deny_even_with_display_allow :
  let deny_translation := assume_deny 4 translation Any 19 in
  with_t p0 (new_policy [cite; trans; display; deny_translation]) [old_policy] [record0] body =
    fails_t permission_denied.
Proof. vm_compute. reflexivity. Qed.
Example unrelated_provider_deny_does_not_apply :
  let deny_display := assume_deny 4 derived_display (OneOf [mkId 8]) 19 in
  with_t p0 (new_policy [cite; trans; display; deny_display]) [old_policy] [record0] body =
    result ok_quote (DT (trans0 test_provider 14)).
Proof. vm_compute. reflexivity. Qed.
Example current_external_deny_preserves_historic_permission :
  let deny_external := assume_deny 4 external_model (OneOf [test_provider]) 19 in
  with_t p0 (new_policy [cite; trans; display; deny_external]) [old_policy] [record0] body =
    result ok_quote (DT (trans0 test_provider 14)).
Proof. vm_compute. reflexivity. Qed.
Example quote_lease_can_bind_translation :
  run p0 manifest (anchor_revocation 2 11) [old_policy] [record0] body =
    result (DQ (quote0 verified0 11)) (DT (trans0 test_provider 11)).
Proof. vm_compute. reflexivity. Qed.

(* C-09: keep the wide provider symbolic to avoid constructing 2^64 unary nodes. *)
Definition wide_current := new_policy [cite; trans; assume_allow 3 derived_display Any 14].
Definition wide_history := mkPolicy (mkId 1) 4 5
  [assume_allow 1 external_model Any 9] [] [] [] [] [].
Example unbounded_record_provider_passes_pure_gate : forall v,
  with_t p0 wide_current [wide_history] [record external_model 3 (mkId 4) 8 [byte1] (mkId v)] body =
  result ok_quote (DT (trans0 (mkId v) 14)).
Proof. intro v. vm_compute. reflexivity. Qed.
Example c09 :
  exists v, ~ bounded v /\
  with_t p0 wide_current [wide_history] [record external_model 3 (mkId 4) 8 [byte1] (mkId v)] body =
  result ok_quote (DT (trans0 (mkId v) 14)).
Proof.
  exists (2^64). split.
  - unfold bounded, bounded_width. apply Nat.lt_irrefl.
  - apply unbounded_record_provider_passes_pure_gate.
Qed.

(* §5.1: G3 checks representation bounds in auth, without E0b review semantics. *)
Example auth_representability_changes_g3 :
  let auth_pi key := mkPolicy (mkId 2) 8 30 [cite; trans; display] [] [] [] []
    [mkAuthEntry (mkId 1) (mkId key) (mkId 1) Any 9 8 None] in
  with_t p0 (auth_pi 1) [old_policy] [record0] body = result ok_quote (DT (trans0 test_provider 14)) /\
  with_t p0 (auth_pi 256) [old_policy] [record0] body = UnitW invalid_policy.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example shared_anchor_id_does_not_hide_page_conflict :
  cover (snapshot [left_anchor; anchor 2 3 2 99 verified])
    current 10 test_rev test_fac 3 2 = None.
Proof. vm_compute. reflexivity. Qed.
Example unused_payload_rows_do_not_affect_T :
  with_t p0 current [old_policy] [record0] ((qid, [byte1]) :: body) =
  result ok_quote (DT (trans0 test_provider 14)).
Proof. vm_compute. reflexivity. Qed.
Example revoked_display_basis_preserves_Q :
  let pi := mkPolicy (mkId 2) 8 30 [cite; trans; display] [(mkId 3,10)] [] [] [] [] in
  with_t p0 pi [old_policy] [record0] body = fails_t permission_revoked.
Proof. vm_compute. reflexivity. Qed.

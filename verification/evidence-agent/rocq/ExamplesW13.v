(* W13. Synthetic first failures. The expected slots are fixed before
   computing gate_a. Build the Prefix witnesses separately, without T4r
   or any implication from the output of the gate to a trace. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types AdmissibleA
  ManifestRefl InputRefl PolicyAlg PolicyRefl PageRefl PepRefl GateA GateASound
  FirstFailureSpec FirstFailurePrefix FirstFailureRows FirstFailureG FirstFailureQ
  ExamplesA ExamplesW3 ExamplesW4 ExamplesW10.
From Idris Require ExamplesW5.
Import ListNotations.

Definition Trace (C : Chain) k w (d : Decision) :=
  Prefix C k w /\
  match d with
  | DW why => k < row_count C /\ Fail C k w why
  | _ => k = row_count C
  end.

Lemma trace_first : forall C k w why, Trace C k w (DW why) -> First C why.
Proof. intros C k w why (P & B & F). exact (first_at C k w why B P F). Qed.

Lemma trace_success : forall C k w d, Trace C k w d -> Allowed d -> Success C.
Proof.
  intros C k w [q|tr|why] [P E] H.
  - now exists w; rewrite <- E.
  - now exists w; rewrite <- E.
  - destruct H as [[q D]|[tr D]]; discriminate.
Qed.

Definition Whole p e u k w why :=
  gate_a p e u = UnitW why /\ k < 6 /\
  Prefix (FirstFailureSpec.G p e u) k w /\ Fail (FirstFailureSpec.G p e u) k w why.

Local Ltac compute_eq := vm_compute; reflexivity.
Local Ltac bound := cbn [row_count FirstFailureSpec.G QS TS SXChain]; lia.
Local Ltac next_from prev := apply prefix_step with (w := prev); [bound| |].
Local Ltac g_prefix :=
  lazymatch goal with
  | |- Prefix _ 0 _ => reflexivity
  | |- Prefix _ 1 (GSk ?sk) =>
      next_from Start; [reflexivity|exists sk; split; reflexivity]
  | |- Prefix _ (S ?k) ?w =>
      next_from w; [g_prefix|split; [|reflexivity]];
      lazymatch k with
      | 1 => apply L3_5
      | 2 => apply L5_4
      | 3 => apply L5_6
      | 4 => apply L6_1
      end; compute_eq
  end.
Local Ltac whole_failure :=
  split; [compute_eq|]; split; [bound|]; split; [g_prefix|];
  split; [|reflexivity].

(* F-002 uses raw = no_payload, including the empty skeleton bytes. *)
Definition broken := snapshot [left_anchor; left_anchor].
Definition duplicate := new_policy [cite; cite].
Definition ge := env broken duplicate [] [].
Definition qe := env manifest (new_policy []) [] [].
Definition te := env manifest current [] [].
Definition qp := one_sq (eid entry) 0 0 None.

Example G1_before_G2 : Whole p0 ge (mkRawUnit [byte1] []) 0 Start malformed_unit.
Proof. whole_failure. reflexivity. Qed.

Example G2_before_G3 :
  Whole p0 ge no_payload 1 (GSk skeleton) invalid_snapshot /\
  Whole p0 (env manifest duplicate [] []) no_payload 2 (GSk skeleton) invalid_policy.
Proof.
  split; whole_failure.
  - apply (false_ref _ _ (L3_5 _ _ _)). compute_eq.
  - apply (false_ref _ _ (L5_4 _ _)). compute_eq.
Qed.

Definition selected n := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) (Some (mkId n)).
Definition forward := mkSk (mkId 7) [translation_item; quote_item page_request].
Example G4_G5_G6 :
  Whole p0 (mkEnv manifest current [] [] ctx 38) no_payload 3 (GSk skeleton) stale_policy /\
  Whole p0 (mkEnv manifest current [] [] (selected 256) 10) no_payload
    4 (GSk skeleton) invalid_context /\
  Whole (params all_boundaries forward provider_parse) te no_payload 5 (GSk forward) invalid_unit.
Proof.
  split; [|split]; whole_failure.
  - apply (false_ref _ _ (L5_6 _ _)). compute_eq.
  - apply (false_ref _ _ (L6_1 _ _)). compute_eq.
  - apply (false_ref _ _ (L7_1 _ _ _)). compute_eq.
Qed.

Local Ltac full_G :=
  apply G_full_prefix; eexists; split; [reflexivity|];
  split; [reflexivity|apply preflight_sound; compute_eq].

Example zero_limit :
  gp_nmax empty_p = 0 /\
  gate_a empty_p te no_payload = UnitOk header0 [] /\
  Prefix (FirstFailureSpec.G empty_p te no_payload) 6 (GSk empty_sk).
Proof. split; [reflexivity|]. split; [compute_eq|full_G]. Qed.

(* All synthetic SQs use off = 0. There is exactly one entry, with
   empty att. QS3a and QS3b are checked directly on both endpoints. *)
Definition QTrace p e ev len pr d k :=
  Trace (QS p e ev 0 len pr) k (if k =? 0 then Start else QEntry entry) d.

Local Ltac q_prefix :=
  lazymatch goal with
  | |- Prefix _ 0 _ => reflexivity
  | |- Prefix _ 1 _ =>
      next_from Start; [reflexivity|exists entry; split; [split; [left|]|]; reflexivity]
  | |- Prefix _ (S ?k) _ =>
      next_from (QEntry entry); [q_prefix|];
      lazymatch k with
      | 1 => split; [apply (false_ref _ _ (revEb_ref _ _ _)); compute_eq|reflexivity]
      | 2 => split; [split; vm_compute; lia|reflexivity]
      | 3 => split; [intros (a & [<-|[<-|[]]] & N); discriminate|reflexivity]
      | 4 => split; [intros (a & [<-|[<-|[]]] & U & _); discriminate|reflexivity]
      | 5 => split; [right|]; reflexivity
      | 6 => apply permission_pass_ref; compute_eq
      | 7 =>
          split; [right|reflexivity];
          first [exists test_fac, true; split; [reflexivity|right; reflexivity]
                |exists test_fac, false; split; [reflexivity|left]];
          unfold PageRange;
          match goal with
          | |- PageSpec.Covered ?m ?pi ?t ?rv ?f ?s ?n /\ _ =>
              let H := fresh "page" in
              assert (H : PageAlg.cover m pi t rv f s n =
                Some ([mkId 12; mkId 14], [mkId 1; mkId 2])) by compute_eq;
              apply L10_2_some in H as (C & P & _); now split
          end
      end
  end.

Local Ltac q_failure :=
  lazymatch goal with
  | |- Fail _ 0 _ _ => split; [intros (x & [<-|[]] & E); discriminate|reflexivity]
  | |- Fail _ 1 _ _ => split; [apply revEb_ref; compute_eq|reflexivity]
  | |- Fail _ 2 _ _ => split; [left|]; reflexivity
  | |- Fail _ 3 _ _ =>
      split; [|reflexivity];
      first [exists 0; split; [left|]; reflexivity | exists 4; split; [right; left|]; reflexivity]
  | |- Fail _ 4 _ _ =>
      split; [|reflexivity]; exists 0; split; [left; reflexivity|];
      split; [reflexivity|intros []]
  | |- Fail _ 5 _ _ => split; [exists (mkId 42); split; [reflexivity|discriminate]|reflexivity]
  | |- Fail _ 6 _ _ => apply permission_fail_ref; compute_eq
  | |- Fail _ 7 _ _ =>
      split; [exists test_fac; split; [reflexivity|apply L10_2_none; compute_eq]|reflexivity]
  end.

Local Ltac q_trace :=
  unfold QTrace, Trace; cbn [Nat.eqb ok_quote];
  split; [q_prefix|first [reflexivity|split; [bound|q_failure]]].

Definition Solo p e ev len pr h why k :=
  gate_a p e no_payload = UnitOk h [mkItem qid KQ (DW why)] /\
  Prefix (FirstFailureSpec.G p e no_payload) 6 (GSk (mkSk (mkId 7) [SQ qid ev 0 len pr])) /\
  QTrace p e ev len pr (DW why) k.

Local Ltac solo := split; [compute_eq|]; split; [full_G|q_trace].

Definition entry_revoked := mkPolicy (mkId 2) 8 30 [cite] [] [] [(eid entry,10)] [] [].
Example QS1_refusals :
  Solo (one_sq (mkId 40) 0 0 None) te (mkId 40) 0 None header0 missing_entry 0 /\
  Solo qp (env manifest entry_revoked [] []) (eid entry) 0 None header0 evidence_revoked 1.
Proof. split; solo. Qed.

Example QS2_before_QS5 :
  Solo qp qe (eid entry) 0 None header0 bad_span 2 /\
  Solo (one_sq (eid entry) 0 4 None) qe (eid entry) 4 None header0 permission_unknown 6.
Proof. split; solo. Qed.

Example QS4_before_QS5 :
  Solo (one_sq (eid entry) 0 4 None)
    (mkEnv manifest (new_policy []) [] [] (selected 42) 10) (eid entry) 4 None
    (mkHeader (mkId 7) (mkId 5) (mkId 2) (selected 42) 10) context_mismatch 5.
Proof. solo. Qed.

Example QS5_deny :
  Solo (one_sq (eid entry) 0 4 None) (env manifest (new_policy [assume_deny 4 citation Any 19]) [] [])
    (eid entry) 4 None header0 permission_denied 6.
Proof. solo. Qed.

Example blind_input :
  Solo (page_p false) page_env (eid entry) 4 page_request header0 unverified_page 7.
Proof. solo. Qed.

(* A mixed unit always compares the whole header and list, then exhibits
   the G, QS, TS and SX witnesses for that very list. *)
Definition slots q tr :=
  [mkItem qid KQ q; mkItem tid (KT qid) tr; mkItem xid (KX 99) (DW unsupported_type)].
Definition triple pr := mkSk (mkId 7) [quote_item pr; translation_item; unknown_item].
Definition Mixed p e pl pr q k tr l w :=
  gate_a p e (mkRawUnit [] pl) = UnitOk header0 (slots q tr) /\
  Prefix (FirstFailureSpec.G p e (mkRawUnit [] pl)) 6 (GSk (triple pr)) /\
  QTrace p e (eid entry) 4 pr q k /\
  Trace (TS p e pl (slots q tr) 1 tid qid) l w tr /\
  Trace SXChain 0 Start (DW unsupported_type).

Definition basis_q := quote0 verified0 28.
Definition payload_tp := mkTP (mkId 9) (mkId 4).
Definition after_record r := TRecord 0 basis_q [] payload_tp r.
Definition after_parse gs := TSegments 0 basis_q [] payload_tp record0 gs.

Local Ltac t_prefix :=
  lazymatch goal with
  | |- Prefix _ 0 _ => reflexivity
  | |- Prefix _ 1 (TBasis 0 ?q) =>
      next_from Start; [reflexivity|exists 0, q; split; [split; [lia|reflexivity]|reflexivity]]
  | |- Prefix _ 2 (TBytes 0 ?q ?b) =>
      next_from (TBasis 0 q); [t_prefix|split; [compute_eq|exists b; split; [left|]; reflexivity]]
  | |- Prefix _ 3 (TPayload 0 ?q ?b ?tp) =>
      next_from (TBytes 0 q b); [t_prefix|exists tp; split; reflexivity]
  | |- Prefix _ 4 (TRecord 0 ?q ?b ?tp ?r) =>
      next_from (TPayload 0 q b tp); [t_prefix|exists r; split; [|reflexivity]];
      split; [compute_eq|split; [left|]; reflexivity]
  | |- Prefix _ 5 ?w =>
      next_from w; [t_prefix|split; [apply L8_1_match; compute_eq|reflexivity]]
  | |- Prefix _ 6 ?w =>
      next_from w; [t_prefix|split; [apply L8_1_pol; compute_eq|reflexivity]]
  | |- Prefix _ 7 (TSegments 0 ?q ?b ?tp ?r ?gs) =>
      next_from (TRecord 0 q b tp r); [t_prefix|exists gs; split; reflexivity]
  | |- Prefix _ 8 ?w =>
      next_from w; [t_prefix|split; [apply segments_ok_ref; [apply k1b_ref|]; compute_eq|reflexivity]]
  | |- Prefix _ (S _) ?w =>
      next_from w; [t_prefix|apply permission_pass_ref; compute_eq]
  end.

Local Ltac t_failure :=
  lazymatch goal with
  | |- Fail _ 0 _ _ =>
      split; [intros ([|j] & q & L & E); [discriminate|lia]|reflexivity]
  | |- Fail _ 1 _ _ => first [left; split; reflexivity|right; split; [vm_compute; lia|reflexivity]]
  | |- Fail _ 2 _ _ => split; reflexivity
  | |- Fail _ 3 _ _ => first [left; split; reflexivity|right; split; [vm_compute; lia|reflexivity]]
  | |- Fail _ 4 _ _ => split; [apply (false_ref _ _ (L8_1_match _ _ _ _ _)); compute_eq|reflexivity]
  | |- Fail _ 5 _ _ => split; [apply (false_ref _ _ (L8_1_pol _ _ _)); compute_eq|reflexivity]
  | |- Fail _ 6 _ _ => split; reflexivity
  | |- Fail (TS ?p ?e _ _ _ _ _) 7 (TSegments _ ?q _ _ _ ?gs) _ =>
      split; [|reflexivity];
      apply (false_ref _ _ (segments_ok_ref p (env_m e) q gs (proj1 (k1b_ref (env_m e)) eq_refl)));
      compute_eq
  | |- Fail _ _ _ _ => apply permission_fail_ref; compute_eq
  end.

Local Ltac mixed :=
  unfold Mixed; split; [compute_eq|]; split; [full_G|]; split; [q_trace|];
  split; [|split; [reflexivity|split; [bound|reflexivity]]];
  unfold Trace; cbv beta iota delta [after_record after_parse];
  split; [t_prefix|first [reflexivity|split; [bound|t_failure]]].

Definition q_bad p e why k :=
  Mixed p e body page_request (DW why) k (DW missing_basis) 0 Start.
Definition with_oracle g := params g skeleton provider_parse.
Definition no_at_zero : gbw_type := fun _ _ _ i => if i =? 0 then Some false else None.
Definition silent : gbw_type := fun _ _ _ _ => None.

Example no_before_unknown :
  q_bad (with_oracle no_at_four) ExamplesW5.env0 bad_span 3 /\
  q_bad (with_oracle no_at_zero) ExamplesW5.env0 bad_span 3 /\
  q_bad (with_oracle silent) ExamplesW5.env0 unverified_boundary 4.
Proof. split; [|split]; unfold q_bad; mixed. Qed.

Definition conflict_env pi := env conflict_manifest pi [old_policy] [record0].
Definition fallback_req := Some (mkPageRequest test_fac true).
Example QS5_before_QS6 :
  q_bad p0 (conflict_env (new_policy [])) permission_unknown 6 /\
  q_bad p0 (conflict_env (new_policy [cite])) unverified_page 7 /\
  Mixed (params all_boundaries (triple fallback_req) provider_parse)
    (conflict_env current) body fallback_req (DQ textonly_quote) 8
    (DT (trans0 test_provider 14)) 10
    (TSegments 0 textonly_quote [] payload_tp record0 translated).
Proof. split; [|split]; try unfold q_bad; mixed. Qed.

Definition live_env pi := env manifest pi [old_policy] [record0].
Definition revoked_object := mkPolicy (mkId 2) 8 30 [cite; trans; display]
  [] [(test_rev,10)] [] [] [].
Example object_before_basis :
  q_bad p0 (live_env revoked_object) permission_revoked 6.
Proof. unfold q_bad. mixed. Qed.

Example assembled_prefixes :
  Mixed p0 ExamplesW5.env0 body page_request ok_quote 8
    (DT (trans0 test_provider 14)) 10 (after_parse translated).
Proof. mixed. Qed.

Definition t_bad p e pl why k w := Mixed p e pl page_request ok_quote 8 (DW why) k w.
Definition malformed_row : Payload := [(tid,[byte1])].
Example TS2_before_TS3 :
  t_bad p0 te [] W2Types.missing_payload 1 (TBasis 0 basis_q) /\
  t_bad p0 te (malformed_row ++ malformed_row) ambiguous_payload 1 (TBasis 0 basis_q) /\
  t_bad p0 te malformed_row malformed_payload 2 (TBytes 0 basis_q [byte1]).
Proof. split; [|split]; unfold t_bad; mixed. Qed.

Example TS4_counts :
  t_bad p0 te body W2Types.missing_record 3 (TPayload 0 basis_q [] payload_tp) /\
  t_bad p0 (env manifest current [] [record0;record0]) body ambiguous_record
    3 (TPayload 0 basis_q [] payload_tp).
Proof. split; unfold t_bad; mixed. Qed.

Definition bad_auth pi :=
  mkPolicy (policy_id pi) (iss pi) (ttl pi) (rules pi) [] [] [] []
    [mkAuthEntry (mkId 1) (mkId 256) (mkId 1) Any 9 8 None].
Definition bad_history pi r := env manifest pi [bad_auth old_policy] [r].
Definition wrong_lang := record external_model 3 (mkId 5) 8 [byte1] test_provider.
Example G3_TS5a_TS5b :
  Whole p0 (bad_history (bad_auth current) record0) (mkRawUnit [] body)
    2 (GSk skeleton) invalid_policy /\
  t_bad p0 (bad_history current wrong_lang) body record_mismatch 4 (after_record wrong_lang) /\
  t_bad p0 (bad_history current record0) body invalid_record 5 (after_record record0).
Proof.
  split.
  - whole_failure. apply (false_ref _ _ (L5_4 _ _)). compute_eq.
  - split; unfold t_bad; mixed.
Qed.

Definition no_response := record external_model 3 (mkId 4) 8 [] test_provider.
Definition gap := [mkSeg 0 1 [97]; mkSeg 2 2 [98]].
Example TS6_TS7 :
  t_bad p0 (env manifest current [old_policy] [no_response]) body
    malformed_response 6 (after_record no_response) /\
  t_bad (params all_boundaries skeleton (fun _ => Some gap)) ExamplesW5.env0 body
    bad_segmentation 7 (after_parse gap).
Proof. split; unfold t_bad; mixed. Qed.

(* The two independent choices range over all four PolicyDecision values.
   Revocation targets the basis of the corresponding Allow, never test_rev. *)
Definition chosen_rules a yes no : list Rule :=
  match a with Allow | Deny Revoked => [yes] | Unknown => [] | Deny RuleDenied => [no] end.
Definition revoked_basis a n : list (BasisId * Time) :=
  match a with Deny Revoked => [(mkId n,10)] | _ => [] end.
Definition rights a b :=
  mkPolicy (mkId 2) 8 30
    (cite :: chosen_rules a trans (assume_deny 4 translation Any 19) ++
             chosen_rules b display (assume_deny 5 derived_display (OneOf [test_provider]) 19))
    (revoked_basis a 2 ++ revoked_basis b 3) [] [] [] [].

Definition expected_T a b :=
  match a with
  | Allow =>
      match b with
      | Allow => DT (trans0 test_provider 14)
      | Unknown => DW permission_unknown
      | Deny RuleDenied => DW permission_denied
      | Deny Revoked => DW permission_revoked
      end
  | Unknown => DW permission_unknown
  | Deny RuleDenied => DW permission_denied
  | Deny Revoked => DW permission_revoked
  end.
Definition depth_T a b :=
  match a with Allow => match b with Allow => 10 | _ => 9 end | _ => 8 end.

Example TS8_matrix : forall a b,
  eval (rights a b) (translation_req ctx test_rev 10) = a /\
  eval (rights a b) (display_req ctx test_rev test_provider 10) = b /\
  Mixed p0 (live_env (rights a b)) body page_request ok_quote 8
    (expected_T a b) (depth_T a b) (after_parse translated).
Proof.
  intros [|[|]|] [|[|]|].
  all: split; [compute_eq|split; [compute_eq|]].
  all: cbn [depth_T expected_T]; mixed.
Qed.

Corollary TS8a_stops : forall a b, a <> Allow ->
  forall v, ~ Prefix (TS p0 (live_env (rights a b)) body
    (slots ok_quote (expected_T a b)) 1 tid qid) 9 v.
Proof.
  intros a b N v.
  destruct (TS8_matrix a b) as (_ & _ & _ & _ & _ & [P F] & _).
  assert (D : depth_T a b = 8) by (destruct a; [contradiction|reflexivity|reflexivity]).
  rewrite D in P, F.
  assert (W : exists why, expected_T a b = DW why).
  { destruct a as [|[|]|]; [contradiction|..]; eexists; reflexivity. }
  destruct W as [why W].
  rewrite W in F, P |- *. destruct F as [_ F].
  eapply fail_stops; [|exact P|exact F|lia].
  apply TS_rows; [apply k1b_ref; reflexivity|].
  cbn [slots map item_pid]. repeat constructor; cbn; intuition discriminate.
Qed.

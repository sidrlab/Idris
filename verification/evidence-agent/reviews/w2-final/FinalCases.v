(* Synthetic fixtures with distinct source, payload and recorded-response coordinates. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types GateA PageAlg.
Import ListNotations.

Definition s1 := mkScheme 1.
Definition rv : RevId := mkId 31.
Definition f : FacId := mkId 32.
Definition provider : ProvId := mkId 11.
Definition cx := mkContext (mkId 2) (mkId 3) (mkId 4) (mkId 5) (Some rv).
Definition ev : EvId := mkId 30.
Definition src := [120; 1576; 1614; 1578; 1587; 8238; 121].
Definition e := mkEntry ev rv (Some 12) (mkId 33) 4 src [120] [122] [] (mkId 34).
Definition anchor id start len fac pg :=
  mkAnchor (mkId id) rv start len fac (mkId pg) [] verified (mkBasis 0 None (mkId 35)).
Definition aa :=
  [anchor 4 5 2 f 5; anchor 2 7 1 f 7; anchor 3 8 1 f 5; anchor 1 9 1 f 9;
   anchor 5 5 5 (mkId 42) 2; anchor 6 4 1 f 8].
Definition m := mkManifest 1 [e] aa.
Definition page_ok := Verified f [mkId 5; mkId 7; mkId 5; mkId 9]
  [mkId 1; mkId 2; mkId 3; mkId 4].
Definition qid : PropId := mkId 1.
Definition tid : PropId := mkId 2.
Definition qitem := SQ qid ev 1 5 (Some (mkPageRequest f false)).
Definition sk := mkSk (mkId 7)
  [qitem; SX (mkId 4) 99 []; ST tid qid; ST (mkId 3) qid;
   SQ (mkId 5) (mkId 99) 0 0 None].
Definition rule id eff op prov lo hi :=
  mkRule (mkId id) eff Any (OneOf [rv]) Any Any op prov (mkId id) lo hi.
Definition rel := [rule 1 AllowRule citation Any 0 28;
  rule 2 AllowRule translation Any 0 25;
  rule 3 AllowRule derived_display (OneOf [provider]) 0 20].
Definition current rules re auth :=
  mkPolicy (mkId 90) 0 30 rules [] [] re [(mkId 5,11);(mkId 6,11)] auth.
Definition hist id at_rev auth :=
  mkPolicy (mkId id) 6 3 [rule 4 AllowRule external_model (OneOf [provider]) 7 9]
    at_rev [] [] [] auth.
Definition auth key := mkAuthEntry (mkId 4) (mkId key) (mkId 3)
  (OneOf [mkId 99]) 10 2 (Some 0).
Definition witness_byte := mkByte 7 eq_refl.
Definition parse_good := [mkSeg 0 2 [1564;97]; mkSeg 2 3 [8206;98]].
Definition parse_split := [mkSeg 0 1 [97]; mkSeg 1 4 [98]].
Definition parse_ctrl := [mkSeg 0 5 [8238;97]].
Definition parse bs : option (list Seg) :=
  match bytes_to_nats bs with
  | [7] => Some parse_good | [8] => Some parse_split | [9] => Some parse_ctrl
  | _ => None
  end.
Definition payload (bs : Bytes) : option TP :=
  match bs with [] => Some (mkTP (mkId 8) (mkId 5)) | _ => None end.
Definition aw (w : Text) (sot eot : bool) j : option bool :=
  match sot, eot, j with
  | false, true, 2 =>
      if list_eq_dec Nat.eq_dec w ([120] ++ src ++ [122]) then Some true else None
  | _, _, 4 | _, _, 7 => Some true
  | _, _, 3 | _, _, 6 => Some false
  | _, _, _ => None
  end.
Definition params := mkGateParams s1 5 aw (fun _ => Some sk) payload parse (fun _ => mkId 92).
Definition rec off time resp :=
  mkPepRecord (mkId 8) external_model (c_subj cx) rv (c_ter cx) (c_pur cx)
    off 5 (mkId 5) (Some (mkId 36)) provider (mkId 12) (mkId 37) resp time (mkId 91).
Definition observed := rec 5 8 [witness_byte].
Definition req := mkRawUnit [] [(tid, []); (mkId 3, [witness_byte])].
Definition run pi h o t := gate_a params (mkEnv m pi h o cx t) req.
Definition quote vu :=
  DQ (mkQuote qid [1576;1614;1578;1587;8238] ev 1 5 rv (eobj e) (orig e)
    5 (mkId 92) (mkId 90) page_ok vu).
Definition tran vu :=
  DT (mkTrans tid qid rv 5 5 (mkId 5) parse_good Unreviewed
    (mkId 8) provider (mkId 12) (Some (mkId 36)) vu).
Definition result now q first other :=
  UnitOk (mkHeader (mkId 7) (mkId 92) (mkId 90) cx now)
    [mkItem qid KQ q; mkItem (mkId 4) (KX 99) (DW unsupported_type);
     mkItem tid (KT qid) first; mkItem (mkId 3) (KT qid) other;
     mkItem (mkId 5) KQ (DW missing_entry)].
Definition base_policy := current rel [] [].
Definition prior := hist 91 [] [].

Example four_page_runs :
  cover m base_policy 10 rv f 5 5 =
  Some ([mkId 5; mkId 7; mkId 5; mkId 9], [mkId 1; mkId 2; mkId 3; mkId 4]).
Proof. vm_compute. reflexivity. Qed.

Example fragment_window_and_observed_response :
  run base_policy [prior] [observed] 10 =
    result 10 (quote 28) (tran 20) (DW malformed_payload).
Proof. vm_compute. reflexivity. Qed.

Example internal_split_and_forbidden_target_only_reject_own_T :
  run base_policy [prior] [rec 5 8 [mkByte 8 eq_refl]] 10 =
    result 10 (quote 28) (DW bad_segmentation) (DW malformed_payload) /\
  run base_policy [prior] [rec 5 8 [mkByte 9 eq_refl]] 10 =
    result 10 (quote 28) (DW bad_segmentation) (DW malformed_payload).
Proof. vm_compute. split; reflexivity. Qed.

Example history_at_decide_and_revocation_boundary :
  run base_policy [hist 91 [(mkId 4,9)] []] [observed] 10 =
    result 10 (quote 28) (tran 20) (DW malformed_payload) /\
  run base_policy [hist 91 [(mkId 4,8)] []] [observed] 10 =
    result 10 (quote 28) (DW invalid_record) (DW malformed_payload) /\
  run base_policy [prior] [rec 5 9 [witness_byte]] 10 =
    result 10 (quote 28) (DW invalid_record) (DW malformed_payload).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example current_auth_width_controls_G3 :
  run (current rel [] [auth 255; auth 255]) [prior] [observed] 10 =
    result 10 (quote 28) (tran 20) (DW malformed_payload) /\
  run (current rel [] [auth 256; auth 256]) [prior] [observed] 10 =
    UnitW invalid_policy.
Proof. vm_compute. split; reflexivity. Qed.

Example historical_auth_width_only_on_matching_row :
  run base_policy [hist 91 [] [auth 255]; hist 93 [] [auth 256]] [observed] 10 =
    result 10 (quote 28) (tran 20) (DW malformed_payload) /\
  run base_policy [hist 91 [] [auth 256]; hist 93 [] [auth 255]] [observed] 10 =
    result 10 (quote 28) (DW invalid_record) (DW malformed_payload) /\
  run base_policy [prior; hist 91 [] [auth 255]] [rec 6 8 []] 10 =
    result 10 (quote 28) (DW record_mismatch) (DW malformed_payload).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example evidence_revocation_caps_both_leases :
  let pi := current rel [(ev,12)] [] in
  run pi [prior] [observed] 10 = result 10 (quote 12) (tran 12) (DW malformed_payload) /\
  run pi [prior] [observed] 11 = result 11 (quote 12) (tran 12) (DW malformed_payload) /\
  run pi [prior] [observed] 12 =
    result 12 (DW evidence_revoked) (DW missing_basis) (DW missing_basis).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example translation_provider_pattern_requires_some :
  let pi := current [rule 1 AllowRule citation Any 0 28;
    rule 2 AllowRule translation (OneOf [provider]) 0 25;
    rule 3 DenyRule derived_display (OneOf [provider]) 0 20] [] [] in
  run pi [prior] [observed] 10 =
    result 10 (quote 28) (DW permission_unknown) (DW malformed_payload).
Proof. vm_compute. reflexivity. Qed.

Example zero_span_and_distinct_anchors_with_same_id :
  let conflict := mkManifest 1 [e] [anchor 4 5 2 f 5; anchor 4 5 2 f 9] in
  cover conflict base_policy 10 rv f 6 0 = Some ([], []) /\
  cover conflict base_policy 10 rv f 6 1 = None.
Proof. vm_compute. split; reflexivity. Qed.

(* A page conflict stays local to its quote and that quote's dependants. *)
Definition conflicting_m := mkManifest 1 [e] (anchor 7 6 1 f 8 :: aa).
Definition conflict_policy :=
  mkPolicy (mkId 90) 0 30 rel [] [] [] [(mkId 7,12)] [].

Example required_page_conflict_propagates_to_dependent_T :
  gate_a params (mkEnv conflicting_m conflict_policy [prior] [observed] cx 10) req =
    result 10 (DW unverified_page) (DW missing_basis) (DW missing_basis).
Proof. vm_compute. reflexivity. Qed.

Example fallback_page_conflict_can_shorten_dependent_T :
  let fallback_q := SQ qid ev 1 5 (Some (mkPageRequest f true)) in
  let fallback_sk := mkSk (sk_uid sk) (fallback_q :: tl (sk_items sk)) in
  let p := mkGateParams s1 5 aw (fun _ => Some fallback_sk) payload parse (fun _ => mkId 92) in
  let q := mkQuote qid [1576;1614;1578;1587;8238] ev 1 5 rv (eobj e) (orig e)
    5 (mkId 92) (mkId 90) (TextOnly f) 12 in
  gate_a p (mkEnv conflicting_m conflict_policy [prior] [observed] cx 10) req =
    result 10 (DQ q) (tran 12) (DW malformed_payload).
Proof. vm_compute. reflexivity. Qed.

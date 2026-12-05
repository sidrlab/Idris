(* Synthetic examples of W8 at the level of gate_a: the A1-r4 additions Π-18…Π-20
   and B-18…B-20 (A1_ANALYSIS §7.2, with the errata of PROOF_PLAN §6.2), and the
   model rows of the PROOF_PLAN §4 table that no executable example of W0–W7
   covered at the level of the expected result. Each output is computed
   (vm_compute) and compared with the exact value derived from A1-r5 in the
   comment above it. The fixtures of ExamplesA are reused: p0 decodes the empty
   skeleton bytes to skeleton = ⟨SQ qid, ST tid → qid, SX xid⟩, kid(M) = 5,
   new_policy has pid 2, iss 8 and Δ 30, so Fresh holds on [8, 38). *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextAlg ManifestSpec ManifestAlg ManifestRefl
  BoundarySpec BoundaryAlg BoundaryRefl GateA ExamplesA ViewSpec.
Import ListNotations.

Definition hdr (c : RequestContext) (t : Time) := mkHeader (mkId 7) (mkId 5) (mkId 2) c t.
Definition items_at (q tr : Decision) :=
  [mkItem qid KQ q; mkItem tid (KT qid) tr; mkItem xid (KX 99) (DW unsupported_type)].

(* ---------- Π-18 … Π-20 (КР-01; A1-r5 §5.2–5.4, QS5) ---------- *)

(* Π-18 (+). Two Allow rules match the citation request: cite (rid 1, basis 1)
   and cite2 (rid 5, basis 5). The basis of cite is revoked at 9 ≤ t = 10, so
   RevB(Π, 1, 10) and cite is not LiveAllow; cite2 is. No RevO, no LiveDeny:
   eval = Allow (L5.1), QS5 passes, and Q is the Q of assembled_exact_output.
   Chg(Π, rq) = {0, 28, 0, 28} ∪ {9}; no point is > 10 except 28, so
   lease = min({38} ∪ {28}) = 28 and leaseQ = 28 (no rve, no rva). T as before:
   vu = min(lease translation 19, lease derived_display 14, q.vu 28) = 14.
   Without cite2 the revoked Allow is the only matching active rule: eval =
   Deny(revoked) (fourth branch of eval), DW permission_revoked, and T has no Q
   basis (TS1). *)
Definition cite2 := assume_allow 5 citation Any 28.
Definition pi18 := mkPolicy (mkId 2) 8 30 [cite; cite2; trans; display] [(mkId 1, 9)] [] [] [] [].
Definition pi18_alone := mkPolicy (mkId 2) 8 30 [cite; trans; display] [(mkId 1, 9)] [] [] [] [].
Example pi18_live_allow_survives_basis_revocation :
  run p0 manifest pi18 [old_policy] [record0] body = result ok_quote (DT (trans0 test_provider 14)) /\
  run p0 manifest pi18_alone [old_policy] [record0] body =
    result (DW permission_revoked) (DW missing_basis).
Proof. vm_compute. split; reflexivity. Qed.

(* Π-19 (±). The only citation Allow cite has until = 28. At t = 28 it is not
   active (from ≤ t < until fails) and no other rule matches: eval = Unknown,
   DW permission_unknown, T has no basis. With a second Allow cite35 (rid 5,
   until 35), active at 28: eval = Allow. Chg(Π, rq[28]) = {0, 28, 0, 35}; the only
   point > 28 is 35, so lease = min(38, 35) = 35 = leaseQ. Both Anchors are live
   at 28: Verified [12; 14] [1; 2]. T: at 28 translation (until 19) has ended, so
   TS8 gives DW permission_unknown (translation is checked first). *)
Definition cite35 := assume_allow 5 citation Any 35.
Definition pi19 := new_policy [cite; cite35; trans; display].
Example pi19_single_allow_expires_at_until :
  gate_a p0 (mkEnv manifest current [old_policy] [record0] ctx 28) (mkRawUnit [] body) =
    UnitOk (hdr ctx 28) (items_at (DW permission_unknown) (DW missing_basis)) /\
  gate_a p0 (mkEnv manifest pi19 [old_policy] [record0] ctx 28) (mkRawUnit [] body) =
    UnitOk (hdr ctx 28) (items_at (DQ (quote0 verified0 35)) (DW permission_unknown)).
Proof. vm_compute. split; reflexivity. Qed.

(* Π-20 (−). (a) A live Deny (rid 6) over the two live Allow cite and cite2:
   LiveDeny, so eval = Deny(rule) and DW permission_denied. (b) The same two Allow
   with RevO(test_rev) from 10 ≤ t: eval = Deny(revoked) (first branch),
   DW permission_revoked. In both T has no Q basis. *)
Definition deny6 := assume_deny 6 citation Any 28.
Definition pi20_deny := new_policy [cite; cite2; deny6; trans; display].
Definition pi20_revo := mkPolicy (mkId 2) 8 30 [cite; cite2; trans; display] [] [(test_rev, 10)] [] [] [].
Example pi20_deny_or_object_revocation_over_two_allows :
  run p0 manifest pi20_deny [old_policy] [record0] body =
    result (DW permission_denied) (DW missing_basis) /\
  run p0 manifest pi20_revo [old_policy] [record0] body =
    result (DW permission_revoked) (DW missing_basis).
Proof. vm_compute. split; reflexivity. Qed.

(* ---------- B-18 … B-20 (КР-02; A1-r5 §3.4, L3.8, §4.2, QS3) ---------- *)

(* Fixtures: a policy allowing citation of every revision, a context without a
   selected revision, and units of Q elements only (no payload). *)
Definition cite_any := mkRule (mkId 1) AllowRule Any Any Any Any citation Any (mkId 1) 0 28.
Definition pi_any := new_policy [cite_any].
Definition ctx_any := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) None.
Definition env_any m t := mkEnv m pi_any [] [] ctx_any t.
Definition u_q := mkRawUnit [] [].
Definition sk_of items := mkSk (mkId 7) items.
Definition quote_at (id : PropId) (txt : Text) (ev : EvId) (off len : nat) (rv : RevId) (ob : ObjId)
  (og : OriginId) (aoff : nat) :=
  DQ (mkQuote id txt ev off len rv ob og aoff (mkId 5) (mkId 2) NoClaim 28).

(* B-18 (±). One revision R = «ab» (rev 30, rlen 2) in two windows: e_full is the
   whole revision (base 0, txt «ab»), e_short the fragment «b» (base 1, no
   context, no att). The oracle answers at every inner position Some true, at the
   start of a window Some true only with sot, at its end Some true only with eot,
   and None otherwise. Absolute position p = 1: in e_full j = 1, Some true; in
   e_short j = 0 without sot, None. WF_K holds (K7(c) compares only two Some
   answers: p = 1 gives Some true and None, p = 2 gives Some true twice). L3.8 for
   e = e_full, i = 1, e′ = e_short: BoundaryOK(e_full, 1), and the short window
   answers None ≠ Some false. BoundaryOK differs at the same p: true in e_full,
   false in e_short (None, att empty). QS3 of the quote «b» through e_short gives
   unverified_boundary; the same absolute quote through e_full is released
   (aoff 0 + 1 = 1, lease 28). *)
Definition rev_ab : RevId := mkId 30.
Definition e_full := mkEntry (mkId 20) rev_ab (Some 2) (mkId 31) 0 [97; 98] [] [] [] (mkId 32).
Definition e_short := mkEntry (mkId 21) rev_ab (Some 2) (mkId 31) 1 [98] [] [] [] (mkId 32).
Definition m18 := mkManifest 1 [e_full; e_short] [].
Definition gbw18 : gbw_type := fun W bs be j =>
  if j =? 0 then (if bs then Some true else None)
  else if j =? length W then (if be then Some true else None)
  else Some true.
Definition p18 := params gbw18 (sk_of [SQ (mkId 1) (mkId 20) 1 1 None; SQ (mkId 2) (mkId 21) 0 1 None])
  provider_parse.

Example b18_windows :
  wf_K one_schema gbw18 m18 = true /\
  boundary_oracle gbw18 e_full 1 = Some true /\ boundary_oracle gbw18 e_short 0 = None /\
  att e_full = [] /\ att e_short = [] /\ base e_full + 1 = base e_short + 0 /\
  bstat gbw18 e_full 1 = BYes /\ bstat gbw18 e_short 0 = BUnk.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma b18_WF_K : WF_K one_schema gbw18 m18.
Proof. apply L3_5. exact (proj1 b18_windows). Qed.

Example b18_boundary_ok_differs :
  BoundaryOK gbw18 e_full 1 /\ ~ BoundaryOK gbw18 e_short 0.
Proof.
  split.
  - apply L4_1. vm_compute. reflexivity.
  - rewrite <- L4_1. vm_compute. discriminate.
Qed.

Example b18_L3_8 :
  ask gbw18 e_short (base e_full + 1) <> Some false /\ ask gbw18 e_short (base e_full + 1) = None.
Proof.
  split.
  - apply (L3_8 one_schema gbw18 m18 e_full e_short 1 b18_WF_K).
    + left. reflexivity.
    + right. left. reflexivity.
    + reflexivity.
    + cbn. lia.
    + cbn. lia.
    + exact (proj1 b18_boundary_ok_differs).
  - vm_compute. reflexivity.
Qed.

Example b18_gate :
  gate_a p18 (env_any m18 10) u_q =
    UnitOk (hdr ctx_any 10)
      [mkItem (mkId 1) KQ (quote_at (mkId 1) [98] (mkId 20) 1 1 rev_ab (mkId 31) (mkId 32) 1);
       mkItem (mkId 2) KQ (DW unverified_boundary)].
Proof. vm_compute. reflexivity. Qed.

(* B-19 (±). ب U+0628 and fatha U+064E (rev 33, whole revision). The oracle gbw ≡
   Some true also answers at j = 1, inside the cluster. The model releases both
   halves: «ب» (off 0, len 1) and «َ» (off 1, len 1). That these are true grapheme
   boundaries of R would need FV-A4/A5/A17 (A1-r5 §17.2); the oracle here
   violates FV-A17. *)
Definition rev_ba : RevId := mkId 33.
Definition e_ba := mkEntry (mkId 22) rev_ba (Some 2) (mkId 34) 0 [1576; 1614] [] [] [] (mkId 35).
Definition m_ba := mkManifest 1 [e_ba] [].
Definition sk_halves := sk_of [SQ (mkId 1) (mkId 22) 0 1 None; SQ (mkId 2) (mkId 22) 1 1 None].
Example b19_oracle_always_true_releases_cut_cluster :
  gate_a (params all_boundaries sk_halves provider_parse) (env_any m_ba 10) u_q =
    UnitOk (hdr ctx_any 10)
      [mkItem (mkId 1) KQ (quote_at (mkId 1) [1576] (mkId 22) 0 1 rev_ba (mkId 34) (mkId 35) 0);
       mkItem (mkId 2) KQ (quote_at (mkId 2) [1614] (mkId 22) 1 1 rev_ba (mkId 34) (mkId 35) 1)].
Proof. vm_compute. reflexivity. Qed.

(* B-20 (−), errata PROOF_PLAN §6.2. The same full window with a correct oracle:
   no boundary inside the cluster (j = 1, Some false), boundaries at sot and eot.
   Both halves cut the cluster at their inner end: QS3 gives bad_span (BNo wins);
   the whole cluster (off 0, len 2) is released. With None at j = 1 and no att
   the halves give unverified_boundary; with att = [1] (K7(a): 0 ≤ 1 ≤ 2; K7(b):
   the oracle answers None, not Some false) the position is attested and the
   halves are released. The third case of the errata, a cut only in T at an
   admissible Q (TS7, bad_segmentation), is
   ExamplesA.internal_segment_cluster_split_preserves_quote. *)
Definition gbw_no_inner : gbw_type := fun _ _ _ j => if j =? 1 then Some false else Some true.
Definition gbw_unk_inner : gbw_type := fun _ _ _ j => if j =? 1 then None else Some true.
Definition sk_cluster := sk_of [SQ (mkId 1) (mkId 22) 0 1 None; SQ (mkId 2) (mkId 22) 1 1 None;
  SQ (mkId 3) (mkId 22) 0 2 None].
Definition e_ba_att := mkEntry (mkId 22) rev_ba (Some 2) (mkId 34) 0 [1576; 1614] [] [] [1] (mkId 35).
Definition whole_cluster := quote_at (mkId 3) [1576; 1614] (mkId 22) 0 2 rev_ba (mkId 34) (mkId 35) 0.
Example b20_inner_cut_of_Q :
  gate_a (params gbw_no_inner sk_cluster provider_parse) (env_any m_ba 10) u_q =
    UnitOk (hdr ctx_any 10)
      [mkItem (mkId 1) KQ (DW bad_span); mkItem (mkId 2) KQ (DW bad_span); mkItem (mkId 3) KQ whole_cluster] /\
  gate_a (params gbw_unk_inner sk_cluster provider_parse) (env_any m_ba 10) u_q =
    UnitOk (hdr ctx_any 10)
      [mkItem (mkId 1) KQ (DW unverified_boundary); mkItem (mkId 2) KQ (DW unverified_boundary);
       mkItem (mkId 3) KQ whole_cluster] /\
  gate_a (params gbw_unk_inner sk_cluster provider_parse)
    (env_any (mkManifest 1 [e_ba_att] []) 10) u_q =
    UnitOk (hdr ctx_any 10)
      [mkItem (mkId 1) KQ (quote_at (mkId 1) [1576] (mkId 22) 0 1 rev_ba (mkId 34) (mkId 35) 0);
       mkItem (mkId 2) KQ (quote_at (mkId 2) [1614] (mkId 22) 1 1 rev_ba (mkId 34) (mkId 35) 1);
       mkItem (mkId 3) KQ whole_cluster].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ---------- Model rows of the PROOF_PLAN §4 table ---------- *)

(* E-01 (K1, G2). The same Entry twice in M.E: UnitW invalid_snapshot. *)
Example e01_duplicate_evid_rejected_at_gate :
  run p0 (mkManifest 1 [entry; entry] [left_anchor; right_anchor]) current [old_policy] [record0] body =
    UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.

(* E-02 (K2, G2). A surrogate 0xD800 or the value 0x110000 in txt, cl or cr is
   not a scalar: UnitW invalid_snapshot. rlen is None, so K3 and K5 stay
   satisfied by the context. The control with the largest scalar 0x10FFFF in cr
   passes G2 (T has no payload row: missing_payload). *)
Definition entry_with (t l r : Text) :=
  mkEntry (mkId 2) test_rev None (mkId 7) 3 t l r [] (mkId 9).
Example e02_non_scalar_rejected_at_gate :
  run p0 (mkManifest 1 [entry_with [1576; 55296; 1578; 1587] [] []] [left_anchor; right_anchor])
    current [] [] [] = UnitW invalid_snapshot /\
  run p0 (mkManifest 1 [entry_with source [1114112] []] [left_anchor; right_anchor])
    current [] [] [] = UnitW invalid_snapshot /\
  run p0 (mkManifest 1 [entry_with source [] [57343]] [left_anchor; right_anchor])
    current [] [] [] = UnitW invalid_snapshot /\
  run p0 (mkManifest 1 [entry_with source [] [1114111]] [left_anchor; right_anchor])
    current [] [] [] = result (DQ (quote0 verified0 28)) (DW W2Types.missing_payload).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* E-06 (K4, G2). A second fragment of the same revision with base 2 instead of
   3 puts other scalars at the shared positions 3–5: UnitW invalid_snapshot. *)
Definition entry_shifted := mkEntry (mkId 8) test_rev (Some 7) (mkId 7) 2 source [] [] [] (mkId 9).
Example e06_wrong_base_offset_rejected_at_gate :
  run p0 (mkManifest 1 [entry; entry_shifted] [left_anchor; right_anchor]) current [old_policy]
    [record0] body = UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.

(* P-03 (QS6). Only the left Anchor covers [3, 5) of [3, 7): Covered fails. Without
   fallback DW unverified_page (and T loses its basis); with fallback TextOnly,
   leaseQ over used = [2], no rva: vu 28, and T is released (vu 14). *)
Definition sk_fallback := mkSk (mkId 7)
  [quote_item (Some (mkPageRequest test_fac true)); translation_item; unknown_item].
Example p03_partial_cover :
  run p0 (snapshot [left_anchor]) current [old_policy] [record0] body =
    result (DW unverified_page) (DW missing_basis) /\
  run (params all_boundaries sk_fallback provider_parse) (snapshot [left_anchor]) current
    [old_policy] [record0] body =
    result (DQ (quote0 (TextOnly test_fac) 28)) (DT (trans0 test_provider 14)).
Proof. vm_compute. split; reflexivity. Qed.

(* P-05 (Live, §3.5). A candidate or unavailable Anchor in place of the right one
   is not Live: the range is not covered, DW unverified_page. *)
Example p05_candidate_and_unavailable_not_used :
  run p0 (snapshot [left_anchor; anchor 1 5 2 14 candidate]) current [old_policy] [record0] body =
    result (DW unverified_page) (DW missing_basis) /\
  run p0 (snapshot [left_anchor; anchor 1 5 2 14 unavailable]) current [old_policy] [record0] body =
    result (DW unverified_page) (DW missing_basis).
Proof. vm_compute. split; reflexivity. Qed.

(* P-07 (§3.3). Two Anchors with the same printed label «1» on pages 12 and 14:
   the label is an attribute, the claim is by PageIdx, Verified [12; 14]. *)
Definition labelled (id start len pg : nat) :=
  mkAnchor (mkId id) test_rev start len test_fac (mkId pg) [49] verified (mkBasis 0 None (mkId 9)).
Example p07_label_collision_keeps_pages :
  run p0 (snapshot [labelled 2 3 2 12; labelled 1 5 2 14]) current [old_policy] [record0] body =
    result ok_quote (DT (trans0 test_provider 14)).
Proof. vm_compute. reflexivity. Qed.

(* Π-06 (Fresh, G4). t = 7 < iss = 8: the policy is from the future, UnitW
   stale_policy (t = iss + Δ is ExamplesA.stale_at_exclusive_end). *)
Example pi06_policy_before_issue :
  gate_a p0 (mkEnv manifest current [] [] ctx 7) (mkRawUnit [] []) = UnitW stale_policy.
Proof. vm_compute. reflexivity. Qed.

(* U-10 (§6). Another locale (c_loc 5 instead of 4): the items are equal, only
   h.c changes. *)
Definition ctx_loc := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 5) (Some test_rev).
Example u10_locale_changes_only_header :
  gate_a p0 (mkEnv manifest current [old_policy] [record0] ctx 10) (mkRawUnit [] body) =
    UnitOk (hdr ctx 10) (items_at ok_quote (DT (trans0 test_provider 14))) /\
  gate_a p0 (mkEnv manifest current [old_policy] [record0] ctx_loc 10) (mkRawUnit [] body) =
    UnitOk (hdr ctx_loc 10) (items_at ok_quote (DT (trans0 test_provider 14))).
Proof. vm_compute. split; reflexivity. Qed.

(* B-16 (§2). NFC «é» U+00E9 in revision 40 and NFD «e» U+0065 U+0301 in revision
   41: each Q is the exact slice of its own revision, no normalization. *)
Definition e_nfc := mkEntry (mkId 23) (mkId 40) (Some 1) (mkId 42) 0 [233] [] [] [] (mkId 44).
Definition e_nfd := mkEntry (mkId 24) (mkId 41) (Some 2) (mkId 43) 0 [101; 769] [] [] [] (mkId 45).
Example b16_no_normalization :
  gate_a (params all_boundaries (sk_of [SQ (mkId 1) (mkId 23) 0 1 None; SQ (mkId 2) (mkId 24) 0 2 None])
    provider_parse) (env_any (mkManifest 1 [e_nfc; e_nfd] []) 10) u_q =
    UnitOk (hdr ctx_any 10)
      [mkItem (mkId 1) KQ (quote_at (mkId 1) [233] (mkId 23) 0 1 (mkId 40) (mkId 42) (mkId 44) 0);
       mkItem (mkId 2) KQ (quote_at (mkId 2) [101; 769] (mkId 24) 0 2 (mkId 41) (mkId 43) (mkId 45) 0)].
Proof. vm_compute. reflexivity. Qed.

(* B-07, B-08, B-09 (§4.3, §12.2). Quotes «a PDI» (unpaired PDI), «RLI a» (RLI
   without PDI) and «RLO a» (RLO without PDF), each a whole revision. Bidi
   controls of the source stay in Q (no bad_span). In view each Q is the head of
   its own group, a QB with iso Block; inl = inline_safe(q.txt): false for the
   first two (negative prefix; positive sum), true for the third (an override is
   not an isolate and RLO is not a paragraph separator). *)
Definition e_bidi (id rv : nat) (x : Text) :=
  mkEntry (mkId id) (mkId rv) (Some (length x)) (mkId 46) 0 x [] [] [] (mkId 47).
Definition m_bidi := mkManifest 1 [e_bidi 25 50 [97; 8297]; e_bidi 26 51 [8295; 97];
  e_bidi 27 52 [8238; 97]] [].
Definition sk_bidi := sk_of [SQ (mkId 1) (mkId 25) 0 2 None; SQ (mkId 2) (mkId 26) 0 2 None;
  SQ (mkId 3) (mkId 27) 0 2 None].
Definition bidi_out := UnitOk (hdr ctx_any 10)
  [mkItem (mkId 1) KQ (quote_at (mkId 1) [97; 8297] (mkId 25) 0 2 (mkId 50) (mkId 46) (mkId 47) 0);
   mkItem (mkId 2) KQ (quote_at (mkId 2) [8295; 97] (mkId 26) 0 2 (mkId 51) (mkId 46) (mkId 47) 0);
   mkItem (mkId 3) KQ (quote_at (mkId 3) [8238; 97] (mkId 27) 0 2 (mkId 52) (mkId 46) (mkId 47) 0)].
Definition head_inl (g : Group) : option (bool * Iso) :=
  match head g with QB b => Some (qb_inl b, qb_iso b) | _ => None end.
Example b07_b09_unbalanced_bidi_quotes :
  gate_a (params all_boundaries sk_bidi provider_parse) (env_any m_bidi 10) u_q = bidi_out /\
  map head_inl (snd (view bidi_out)) =
    [Some (false, IsoBlock); Some (false, IsoBlock); Some (true, IsoBlock)] /\
  map (fun g => length (tail g)) (snd (view bidi_out)) = [0; 0; 0].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* T-02, T-03, T-04 (TS7, Partition). A gap, an overlap with the same total
   length, a segment past q.len: only T is withheld, bad_segmentation. *)
Example t02_t04_segments_at_gate :
  run_segments [mkSeg 0 1 [97]; mkSeg 2 2 [98]] = fails_t bad_segmentation /\
  run_segments [mkSeg 0 3 [97]; mkSeg 2 1 [98]] = fails_t bad_segmentation /\
  run_segments [mkSeg 0 5 [97]] = fails_t bad_segmentation.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* S-03 (RecBind, TS5). A record of another subject, territory or purpose:
   record_mismatch for T, Q unchanged. *)
Definition record_for (s : SubjId) (te : TerrId) (pu : PurpId) :=
  mkPepRecord (mkId 9) external_model s test_rev te pu 3 4 (mkId 4) (Some (mkId 13)) test_provider
    (mkId 7) (mkId 21) [byte1] 8 (mkId 1).
Example s03_foreign_decision_mismatch :
  with_t p0 current [old_policy] [record_for (c_subj ctx) (c_ter ctx) (c_pur ctx)] body =
    result ok_quote (DT (trans0 test_provider 14)) /\
  with_t p0 current [old_policy] [record_for (mkId 99) (c_ter ctx) (c_pur ctx)] body =
    fails_t record_mismatch /\
  with_t p0 current [old_policy] [record_for (c_subj ctx) (mkId 99) (c_pur ctx)] body =
    fails_t record_mismatch /\
  with_t p0 current [old_policy] [record_for (c_subj ctx) (c_ter ctx) (mkId 99)] body =
    fails_t record_mismatch.
Proof. vm_compute. repeat split; reflexivity. Qed.

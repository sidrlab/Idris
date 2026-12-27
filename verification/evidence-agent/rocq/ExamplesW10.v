(* Synthetic instances of A1-r5 §13.2. Obtain the premises by reflection
   on the local computations, independently of T4c. Compare the entire gate
   result by computation, then use T4c for the header and the chosen slots. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec InputRefl
  GateA GateASound AdmissibleA GateAComplete ExamplesA ExamplesW3 ExamplesW4
  NonVacuitySpec NonVacuityA ExamplesW7 ExamplesW8.
From Idris Require ExamplesW5 ExamplesW6.
Import ListNotations.

(* Local abbreviations expand in the printed statements. *)
Local Notation "'Run' p e u sk h xs" :=
  (gp_dec_sk p (sb u) = Some sk /\
   AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk /\
   gate_a p e u = UnitOk h xs /\
   h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
         (env_c e) (env_t e)) (at level 10, p, e, u, sk, h, xs at level 9).
Local Notation "'QuoteAt' p e xs i s q" :=
  (AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q /\
   option_map item_dec (nth_error xs i) = Some (DQ q))
  (at level 10, p, e, xs, i, s, q at level 9).
Local Notation "'TransAt' p e u xs i s tr" :=
  (AdmT_a p e (pay u) xs i s tr /\
   option_map item_dec (nth_error xs i) = Some (DT tr))
  (at level 10, p, e, u, xs, i, s, tr at level 9).

Lemma check_header : forall p e u sk h xs,
  gp_dec_sk p (sb u) = Some sk ->
  preflight p (env_m e) (env_policy e) (env_c e) (env_t e) sk = None ->
  gate_a p e u = UnitOk h xs ->
  Run p e u sk h xs.
Proof.
  intros p e u sk h xs D PF OUT. apply preflight_sound in PF.
  destruct (T4c p e u sk D PF) as (h' & ys & E & H & _).
  rewrite OUT in E. injection E as -> _.
  exact (conj D (conj PF (conj OUT H))).
Qed.

Lemma check_quote : forall p e u sk h xs i id ev off len pr q,
  Run p e u sk h xs ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
  admitQ p (env_m e) (env_policy e) (env_c e) (env_t e) id ev off len pr = DQ q ->
  QuoteAt p e xs i (SQ id ev off len pr) q.
Proof.
  intros p e u sk h xs i id ev off len pr q (D & A & OUT & _) POS Q.
  apply admitQ_sound in Q; [|exact (proj1 (proj1 A))].
  destruct (T4c_Q p e u sk h xs i id ev off len pr D A OUT POS) as (x & X & ISSUE).
  split; [exact Q|]. rewrite X. exact (f_equal (@Some _) (ISSUE q Q)).
Qed.

(* The fixtures have just one quote at position 0. A single QR row
   suffices for the AT witness even if a neighbouring T is withheld. *)
Lemma check_translation : forall p e u sk h xs i id qr q tr,
  Run p e u sk h xs ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  AT1 xs i 0 qr q ->
  admitT p e (pay u) [(qr,DQ q)] id qr = DT tr ->
  TransAt p e u xs i (ST id qr) tr.
Proof.
  intros p e u sk h xs i id qr q tr (D & A & OUT & _) POS J T.
  assert (AT : AdmT_a p e (pay u) xs i (ST id qr) tr).
  { apply (admitT_sound p e _ [(qr,DQ q)]); [exact (proj1 (proj1 A))| |exact T].
    intros q' B. unfold find_basis in B. cbn [find fst] in B.
    destruct (ManifestAlg.id_eqb qr qr); [injection B as <-|discriminate].
    exists 0. exact J. }
  destruct (T4c_T p e u sk h xs i id qr D A OUT POS) as (x & X & ISSUE).
  split; [exact AT|]. rewrite X. exact (f_equal (@Some _) (ISSUE tr AT)).
Qed.

Local Ltac compute_run :=
  apply check_header; vm_compute; reflexivity.
Local Ltac quote_at R :=
  eapply check_quote; [exact R|reflexivity|vm_compute; reflexivity].
Local Ltac translation_at R basis :=
  eapply check_translation with (q := basis);
    [exact R|reflexivity|split; [lia|reflexivity]|vm_compute; reflexivity].

(* G1–G9: the length bound can be zero. *)
Definition empty_sk := mkSk (mkId 7) [].
Definition empty_p := with_nmax (params all_boundaries empty_sk provider_parse) 0.
Example empty_at_zero :
  gp_nmax empty_p = 0 /\
  Run empty_p ExamplesW5.env0 no_payload empty_sk header0 [].
Proof.
  split; [reflexivity|].
  assert (R : Run empty_p ExamplesW5.env0 no_payload empty_sk header0 []) by compute_run.
  destruct R as (D & A & _ & H).
  split; [exact D|]. split; [exact A|]. split; [|exact H].
  exact (T4c_empty _ _ _ _ D A eq_refl).
Qed.

(* The same manifest, policy, time and context pass G2–G5. G1 succeeds
   for each skeleton. The two SQs isolate the duplicate from any ST error. *)
Definition forward_sk := mkSk (mkId 7) [translation_item; quote_item page_request].
Definition duplicate_sk := mkSk (mkId 7) [quote_item None; quote_item page_request].
Example rejected_at_G6 :
  ManifestAlg.wf_K one_schema all_boundaries manifest = true /\
  PolicyAlg.wf_policy one_schema current = true /\ PolicyAlg.fresh current 10 = true /\
  InputAlg.wf_c one_schema ctx = true /\
  forall sk, In sk [forward_sk; duplicate_sk] ->
    let p := params all_boundaries sk provider_parse in
    gp_dec_sk p (sb ExamplesW5.u0) = Some sk /\
    ~ AdmUnit p manifest current ctx 10 sk /\
    preflight p manifest current ctx 10 sk = Some invalid_unit /\
    gate_a p ExamplesW5.env0 ExamplesW5.u0 = UnitW invalid_unit.
Proof.
  do 4 (split; [vm_compute; reflexivity|]).
  intros sk [<-|[<-|[]]] p.
  all: split; [reflexivity|].
  all: split; [intros (_ & _ & _ & _ & W); apply L7_1 in W; vm_compute in W; discriminate W|
               split; vm_compute; reflexivity].
Qed.

(* Mixed list, including SX and the exact change of locale in W8 U-10. *)
Definition mixed_env c := mkEnv manifest current [old_policy] [record0] c 10.
Definition mixed_items := items_at ok_quote (DT ExamplesW5.t0).
Example mixed_locale : forall c, In c [ctx; ctx_loc] ->
  Run p0 (mixed_env c) ExamplesW5.u0 skeleton (hdr c 10) mixed_items /\
  QuoteAt p0 (mixed_env c) mixed_items 0 (quote_item page_request) ExamplesW5.q0 /\
  TransAt p0 (mixed_env c) ExamplesW5.u0 mixed_items 1 translation_item ExamplesW5.t0 /\
  nth_error mixed_items 2 = Some (mkItem xid (KX 99) (DW unsupported_type)).
Proof.
  intros c C.
  assert (R : Run p0 (mixed_env c) ExamplesW5.u0 skeleton (hdr c 10) mixed_items)
    by (destruct C as [<-|[<-|[]]]; compute_run).
  split; [exact R|]. destruct C as [<-|[<-|[]]].
  all: split; [quote_at R|split; [translation_at R ExamplesW5.q0|reflexivity]].
Qed.

(* W7(i)–(iv) at P0. NoClaim and Verified, with and without T. *)
Definition pair_items q d := [mkItem qid KQ (DQ q); mkItem tid (KT qid) d].
Definition single_items q := [mkItem qid KQ (DQ q)].
Definition sq_i := SQ qid (mkId 1) 0 1 None.
Definition sq_ii := SQ qid (mkId 1) 0 1 (Some (mkPageRequest (mkId 40) false)).
Definition sq_iii := SQ qid (mkId 3) 0 1 None.
Definition sq_iv := SQ qid (mkId 4) 0 2 (Some (mkPageRequest (mkId 40) false)).

Example P0_i :
  Run P0 (env_i b0) (unit_T b1 b0) sk1 hdr_w (pair_items q_i (DT trans_w)) /\
  QuoteAt P0 (env_i b0) (pair_items q_i (DT trans_w)) 0 sq_i q_i /\
  TransAt P0 (env_i b0) (unit_T b1 b0) (pair_items q_i (DT trans_w)) 1 translation_item trans_w.
Proof.
  assert (R : Run P0 (env_i b0) (unit_T b1 b0) sk1 hdr_w (pair_items q_i (DT trans_w)))
    by compute_run.
  split; [exact R|]. split; [quote_at R|translation_at R q_i].
Qed.

Example P0_ii :
  Run P0 (env_ii b0) (unit_T b2 b0) sk2 hdr_w (pair_items q_ii (DT trans_w)) /\
  QuoteAt P0 (env_ii b0) (pair_items q_ii (DT trans_w)) 0 sq_ii q_ii /\
  TransAt P0 (env_ii b0) (unit_T b2 b0) (pair_items q_ii (DT trans_w)) 1 translation_item trans_w.
Proof.
  assert (R : Run P0 (env_ii b0) (unit_T b2 b0) sk2 hdr_w (pair_items q_ii (DT trans_w)))
    by compute_run.
  split; [exact R|]. split; [quote_at R|translation_at R q_ii].
Qed.

Example P0_iii :
  Run P0 env_iii (unit_Q b3) sk3 hdr_w (single_items q_iii) /\
  QuoteAt P0 env_iii (single_items q_iii) 0 sq_iii q_iii.
Proof.
  assert (R : Run P0 env_iii (unit_Q b3) sk3 hdr_w (single_items q_iii)) by compute_run.
  split; [exact R|quote_at R].
Qed.

Example P0_iv :
  Run P0 env_iv (unit_Q b4) sk4 hdr_w (single_items q_iv) /\
  QuoteAt P0 env_iv (single_items q_iv) 0 sq_iv q_iv.
Proof.
  assert (R : Run P0 env_iv (unit_Q b4) sk4 hdr_w (single_items q_iv)) by compute_run.
  split; [exact R|quote_at R].
Qed.

(* At a withheld slot the reverse use of completeness rules out every
   candidate value. The particular reason comes from the computed output. *)
Lemma withheld_Q : forall p e u sk h xs i id ev off len pr why,
  Run p e u sk h xs ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
  option_map item_dec (nth_error xs i) = Some (DW why) ->
  ~ exists q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q.
Proof.
  intros p e u sk h xs i id ev off len pr why (D & A & OUT & _) S W [q Q].
  destruct (T4c_Q_iff p e u sk h xs i id ev off len pr D A OUT S) as (x & X & IFF).
  rewrite X in W. cbn [option_map] in W. rewrite (proj2 (IFF q) Q) in W. discriminate W.
Qed.

Lemma withheld_T : forall p e u sk h xs i id qr why,
  Run p e u sk h xs ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  option_map item_dec (nth_error xs i) = Some (DW why) ->
  ~ exists tr, AdmT_a p e (pay u) xs i (ST id qr) tr.
Proof.
  intros p e u sk h xs i id qr why (D & A & OUT & _) S W [tr T].
  destruct (T4c_T_iff p e u sk h xs i id qr D A OUT S) as (x & X & IFF).
  rewrite X in W. cbn [option_map] in W. rewrite (proj2 (IFF tr) T) in W. discriminate W.
Qed.

Definition page_sk fallback :=
  mkSk (mkId 7) [quote_item (Some (mkPageRequest test_fac fallback))].
Definition page_p fallback := params all_boundaries (page_sk fallback) provider_parse.
Definition page_env := env conflict_manifest current [] [].

Example conflict_fallback :
  Run (page_p true) page_env no_payload (page_sk true) header0 (single_items textonly_quote) /\
  QuoteAt (page_p true) page_env (single_items textonly_quote) 0
    (quote_item (Some (mkPageRequest test_fac true))) textonly_quote.
Proof.
  assert (R : Run (page_p true) page_env no_payload (page_sk true) header0
    (single_items textonly_quote)) by compute_run.
  split; [exact R|quote_at R].
Qed.

Example conflict_no_fallback :
  Run (page_p false) page_env no_payload (page_sk false) header0
    [mkItem qid KQ (DW unverified_page)] /\
  ~ exists q, AdmQ (page_p false) conflict_manifest current ctx 10 (quote_item page_request) q.
Proof.
  assert (R : Run (page_p false) page_env no_payload (page_sk false) header0
    [mkItem qid KQ (DW unverified_page)]) by compute_run.
  split; [exact R|].
  exact (withheld_Q _ _ _ _ _ _ 0 qid (eid entry) 0 4 page_request unverified_page
    R eq_refl eq_refl).
Qed.

(* W6: the future event for the conflicting anchor caps TextOnly at 20,
   before the citation rule expires at 28. *)
Definition cap_env := env conflict_manifest (anchor_revocation 3 20) [old_policy] [record0].
Definition capped := quote0 (TextOnly test_fac) 20.
Definition cap_items := items_at (DQ capped) (DT ExamplesW5.t0).
Example conflict_lease :
  Run ExamplesW6.p_fb cap_env ExamplesW5.u0 ExamplesW6.sk_fb header0 cap_items /\
  QuoteAt ExamplesW6.p_fb cap_env cap_items 0
    (quote_item (Some (mkPageRequest test_fac true))) capped /\
  TransAt ExamplesW6.p_fb cap_env ExamplesW5.u0 cap_items 1 translation_item ExamplesW5.t0 /\
  q_vu capped = 20 /\ q_vu capped < q_vu textonly_quote.
Proof.
  assert (R : Run ExamplesW6.p_fb cap_env ExamplesW5.u0 ExamplesW6.sk_fb header0 cap_items)
    by compute_run.
  split; [exact R|]. split; [quote_at R|]. split; [translation_at R capped|].
  change (20 = 20 /\ 20 < 28). lia.
Qed.

(* One basis, two distinct translation pids. Only the first payload is
   duplicated in the second run. The two translations share the record. *)
Definition shared_sk := mkSk (mkId 7) [quote_item page_request; translation_item; ST xid qid].
Definition shared_p := params all_boundaries shared_sk provider_parse.
Definition both_u := mkRawUnit [] [(tid, []); (xid, [])].
Definition duplicate_u := mkRawUnit [] [(tid, []); (xid, []); (tid, [])].
Definition second_t := mkTrans xid qid test_rev 3 4 (mkId 4) translated Unreviewed
  (mkId 9) test_provider (mkId 7) (Some (mkId 13)) 14.
Definition shared_items d :=
  [mkItem qid KQ ok_quote; mkItem tid (KT qid) d; mkItem xid (KT qid) (DT second_t)].

Example shared_both :
  let xs := shared_items (DT ExamplesW5.t0) in
  Run shared_p ExamplesW5.env0 both_u shared_sk header0 xs /\
  QuoteAt shared_p ExamplesW5.env0 xs 0 (quote_item page_request) ExamplesW5.q0 /\
  TransAt shared_p ExamplesW5.env0 both_u xs 1 translation_item ExamplesW5.t0 /\
  TransAt shared_p ExamplesW5.env0 both_u xs 2 (ST xid qid) second_t.
Proof.
  intro xs. assert (R : Run shared_p ExamplesW5.env0 both_u shared_sk header0 xs) by compute_run.
  split; [exact R|]. split; [quote_at R|]. split; translation_at R ExamplesW5.q0.
Qed.

Example shared_duplicate :
  let xs := shared_items (DW ambiguous_payload) in
  Run shared_p ExamplesW5.env0 duplicate_u shared_sk header0 xs /\
  QuoteAt shared_p ExamplesW5.env0 xs 0 (quote_item page_request) ExamplesW5.q0 /\
  (~ exists tr, AdmT_a shared_p ExamplesW5.env0 (pay duplicate_u) xs 1 translation_item tr) /\
  TransAt shared_p ExamplesW5.env0 duplicate_u xs 2 (ST xid qid) second_t.
Proof.
  intro xs. assert (R : Run shared_p ExamplesW5.env0 duplicate_u shared_sk header0 xs)
    by compute_run.
  split; [exact R|]. split; [quote_at R|]. split.
  - exact (withheld_T _ _ _ _ _ _ 1 tid qid ambiguous_payload R eq_refl eq_refl).
  - translation_at R ExamplesW5.q0.
Qed.

Definition revoked_env := env manifest revoking [old_policy] [record0].
Definition denied_env :=
  env manifest (new_policy [cite; trans; display; ExamplesW5.deny_display]) [old_policy] [record0].
Example basis_withheld :
  let xs := items_at (DW evidence_revoked) (DW missing_basis) in
  Run p0 revoked_env ExamplesW5.u0 skeleton header0 xs /\
  (~ exists q, AdmQ p0 manifest revoking ctx 10 (quote_item page_request) q) /\
  ~ exists tr, AdmT_a p0 revoked_env body xs 1 translation_item tr.
Proof.
  intro xs. assert (R : Run p0 revoked_env ExamplesW5.u0 skeleton header0 xs) by compute_run.
  split; [exact R|]. split.
  - exact (withheld_Q _ _ _ _ _ _ 0 qid (eid entry) 0 4 page_request evidence_revoked
      R eq_refl eq_refl).
  - exact (withheld_T _ _ _ _ _ _ 1 tid qid missing_basis R eq_refl eq_refl).
Qed.

Example display_denied :
  let xs := items_at ok_quote (DW permission_denied) in
  Run p0 denied_env ExamplesW5.u0 skeleton header0 xs /\
  QuoteAt p0 denied_env xs 0 (quote_item page_request) ExamplesW5.q0 /\
  ~ exists tr, AdmT_a p0 denied_env body xs 1 translation_item tr.
Proof.
  intro xs. assert (R : Run p0 denied_env ExamplesW5.u0 skeleton header0 xs) by compute_run.
  split; [exact R|]. split; [quote_at R|].
  exact (withheld_T _ _ _ _ _ _ 1 tid qid permission_denied R eq_refl eq_refl).
Qed.

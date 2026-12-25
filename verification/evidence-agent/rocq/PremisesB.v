(* W9. The premises of every theorem with premises hold together on concrete data. The theorems about a
   released unit have theirs in ExamplesB, NV_b, NV_a and ENC_b in NonVacuityB. *)
From Stdlib Require Import String List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ExamplesA TextSpec GenericSpec CodecSpec CodecAlg
  CodecTypesAlg CodecRefl CodecTypesRefl TheoremsCodec GateA NonVacuitySpec NonVacuityA ReviewSpec
  AdmissibleB CodecSpecB RegistrySpec StatementsB RegistryAlg GateB ReviewRefl RegistryRefl CodecTypesAlgB
  CodecTypesReflB TheoremsForce TheoremsCons TheoremsRegistry NonVacuityB ExamplesB OmissionsB.
From Idris Require ExamplesS8 ExamplesEncB.
Import ListNotations.

(* ---------- BIND ---------- *)
(* Two model calls with the same translation have one claim. A change of one of the nine fields changes CC. *)
Definition quote_of (rev : RevId) (off len : nat) (txt : Text) : QuoteOut := let q := quote0 verified0 28 in
  mkQuote (q_pid q) txt (q_ev q) (q_off q) len rev (q_obj q) (q_orig q) off (q_kid q) (q_ppid q) (q_page q)
    (q_vu q).
Definition call_of (l : Lang) (pr : ProvId) (mv : ModelVer) (gl : option Digest) (id : RecId) : PepRecord :=
  let r := record0 in mkPepRecord id (rec_op r) (rec_subj r) (rec_obj r) (rec_ter r) (rec_pur r) (rec_aoff r)
    (rec_len r) l gl pr mv (rec_reqd r) (rec_resp r) (rec_top r) (rec_ppid r).
Definition call0 := call_of (mkId 4) test_provider (mkId 7) (Some (mkId 13)).
Definition cc_of_span rev off len txt := canonT (quote_of rev off len txt) record0 translated.
Definition cc_of_call l pr mv gl := canonT (quote0 verified0 28) (call_of l pr mv gl (mkId 9)) translated.
Definition one_field_changed : list CC := [
  cc_of_span (mkId 4) 3 4 source; cc_of_span test_rev 4 4 source; cc_of_span test_rev 3 5 source;
  cc_of_span test_rev 3 4 [1576]; cc_of_call (mkId 5) test_provider (mkId 7) (Some (mkId 13));
  canonT (quote0 verified0 28) record0 []; cc_of_call (mkId 4) (mkId 7) (mkId 7) (Some (mkId 13));
  cc_of_call (mkId 4) test_provider (mkId 8) (Some (mkId 13)); cc_of_call (mkId 4) test_provider (mkId 7) None].
Example BIND_premise : call0 (mkId 9) = record0 /\ call0 (mkId 8) <> record0 /\
  canonT (quote0 verified0 28) (call0 (mkId 8)) translated = cc_a /\
  cc_of_span test_rev 3 4 source = cc_a /\ Forall (fun cc => cc <> cc_a) one_field_changed.
Proof.
  split; [reflexivity|]. split; [intro E; apply (f_equal rec_id) in E; discriminate E|].
  split; [reflexivity|]. split; [reflexivity|]. repeat constructor; intro E; vm_compute in E; discriminate E.
Qed.

(* ---------- ANS, HELD and the label ---------- *)
Example ANS_premise : let g := reg2 [rejA; accB; supersede 5 E 1 2] in let pi := policy ABC in
  Status rv0 pi (Some g) cc_a 10 (Admitted_as (Reviewed [(mkId 50, mkId 2)])) /\
  (forall rp, ~ NegOn rv0 pi g d0 l0 rp) /\ exists w rp, Objection rv0 pi g d0 l0 w rp.
Proof.
  cbv zeta. split; [by_status|]. split; [intros rp; not_in_negs|].
  exists 2. eexists. apply objectsb_ref; [left; reflexivity|vm_compute; reflexivity].
Qed.

(* ---------- AUTH, TRUST, ROT and FALL ---------- *)
(* The keys of B and E are revoked, A gets an earlier end, D and G are new. *)
Definition D := grant 4 14. Definition G := grant 7 17.
Definition rows_l : list RegRow := [rejA; accB; withdraw 5 E 1].
Example AUTH_premise : let pi := policy ABC in let pi' := policy [until 50 A; revoked B; C; window 6 100 D] in
  let g := reg2 rows_l in
  let g' := mkRegistry (mkId 2) [revoked E; F; window 6 100 G] rows_l in
  S7 (reg_rows g) (auth pi) (auth pi') /\ S7 (reg_rows g) (reg_editors g) (reg_editors g') /\
  Status rv0 pi (Some g) cc_a 10 (Admitted_as (Reviewed [(mkId 50, mkId 2)])) /\
  Status rv0 pi' (Some g') cc_a 10 (Withheld review_negative).
Proof. cbv zeta. do 2 (split; [apply s7b_ref; vm_compute; reflexivity|]). split; by_status. Qed.
(* No key is revoked, the new ones have signed no row, and the lists are other lists. *)
Example ROT_premise : let pi := policy ABC in let pi' := policy [until 50 A; B; C; window 6 100 D] in
  let g := reg2 rows_l in
  let g' := mkRegistry (mkId 2) [E; until 60 F; window 6 100 G] rows_l in
  S7 (reg_rows g) (auth pi) (auth pi') /\ S7 (reg_rows g) (reg_editors g) (reg_editors g') /\
  (forall x, In x (reg_rows g) -> SignedRow rv0 x -> RevK pi' g' (row_key x) -> RevK pi g (row_key x)) /\
  (forall b x, In b (skipn (length (auth pi)) (auth pi') ++
      skipn (length (reg_editors g)) (reg_editors g')) ->
    In x (reg_rows g) -> SignedRow rv0 x -> auth_key b <> row_key x) /\
  Status rv0 pi' (Some g') cc_a 10 (Admitted_as (Reviewed [(mkId 50, mkId 2)])).
Proof.
  cbv zeta. do 2 (split; [apply s7b_ref; vm_compute; reflexivity|]).
  split; [intros x _ _ (a & I & _ & R); exfalso; apply R; revert I; vm_compute; intuition (subst; reflexivity)|].
  split; [|by_status]. intros b x [<-|[<-|[]]] [<-|[<-|[<-|[]]]] _; discriminate.
Qed.

(* ---------- CLOSE and OPEN ---------- *)
(* A Reject, an Accept of another language, one of another translation, an event without a signature. *)
Example CLOSE_premise : let new := [rejA; naming 7 accA3; about_other accC; unsigned (withdraw 5 E 3)] in
  forall x, In x new -> ~ Opens rv0 (policy ABC) (reg2 ([accB; conC] ++ new)) d0 l0 x.
Proof.
  intros new x [<-|[<-|[<-|[<-|[]]]]].
  - intros (_ & (V & _) & _). discriminate V.
  - intros (_ & (_ & L) & _). discriminate L.
  - intros (Q & _). discriminate Q.
  - intros (w' & rp & _ & _ & S & _). discriminate S.
Qed.
(* The next revision has a new reviewer, a new editor and a Reject of the new reviewer. *)
Definition by_D : RegRow := dated 7 40 8 9 D Reject.
Example OPEN_premise : let pi := policy ABC in let pi' := policy (ABC ++ [window 6 100 D]) in
  let g := reg2 [accB] in let g' := mkRegistry (mkId 2) (EF ++ [window 6 100 G]) ([accB] ++ [by_D]) in
  Continues pi g pi' g' /\ ~ Opens rv0 pi' g' d0 l0 by_D /\
  Status rv0 pi (Some g) cc_a 10 (Admitted_as (Reviewed [(mkId 50, mkId 2)])) /\
  Status rv0 pi' (Some g') cc_a 11 (Withheld review_negative).
Proof.
  cbv zeta. split; [apply continuesb_ref; vm_compute; reflexivity|].
  split; [intros (_ & (V & _) & _); discriminate V|]. split; by_status.
Qed.

(* ---------- LOC and SET ---------- *)
(* The other registry has no Contested of C, a stranger to the objection of A and to the Accept of B that
   replaces it. The replacement stands in both. The last part is the two theorems applied to these premises. *)
Definition replaced : list RegRow := [rejA; accB; supersede 5 E 1 2].
Example LOC_premise : let g := reg2 (conC :: replaced) in let g' := reg2 replaced in
  exists rp a, rejA = RowR 2 rp /\ accB = RowR 2 a /\ ~ In conC (reg_rows g') /\
  SameOn g g' a /\ SameBy g g' d0 (rc_reviewer (rep_core a)) /\ SameOn g g' rp /\
  (exists w e, Named g w e rp /\ ec_act (ev_core e) = Supersede (repid a)) /\
  (forall w e x, Named g w e rp -> ec_act (ev_core e) = Supersede (repid x) ->
    (exists w', In (RowR w' x) (reg_rows g) \/ In (RowR w' x) (reg_rows g')) ->
    rc_verdict (rep_core x) = Accept -> SameOn g g' x /\ SameBy g g' d0 (rc_reviewer (rep_core x))) /\
  forall pi l, (AccOn rv0 pi g' d0 l a <-> AccOn rv0 pi g d0 l a) /\
    (NegOn rv0 pi g' d0 l rp <-> NegOn rv0 pi g d0 l rp).
Proof.
  intros g g'. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
  split; [intro H; repeat destruct H as [H|H]; try discriminate H; exact H|].
  match goal with |- ?P /\ ?Q /\ ?R /\ ?S /\ ?T /\ _ =>
    assert P as A1; [|assert Q as A2; [|assert R as R1; [|assert S as N; [|assert T as X;
      [|split; [exact A1|split; [exact A2|split; [exact R1|split; [exact N|split; [exact X|]]]]]]]]]] end.
  1, 3: split; [intro w|intros w e T]; unfold g, g'; cbn [reg_rows reg2 In replaced]; split; intro H;
    repeat destruct H as [H|H]; try (rewrite <- H; tauto); try contradiction; try discriminate H; tauto.
  - intros w rp C V W. unfold g, g'. cbn [reg_rows reg2 In replaced]. split; [tauto|]. intros [H|H]; [|exact H].
    injection H as <- <-. discriminate W.
  - do 2 eexists. split; [split; [do 3 right; left; reflexivity|reflexivity]|reflexivity].
  - intros w e x [I _] Ac [w' J] _.
    assert (repid x = mkId 2) as Rx.
    { destruct I as [I|[I|[I|[I|[]]]]]; try discriminate I. injection I as <- <-. injection Ac as Ac. now symmetry. }
    assert (In (RowR w' x) (reg_rows g)) as K by (destruct J as [J|J]; [exact J|now right]).
    destruct K as [K|[K|[K|[K|[]]]]]; try discriminate K; injection K as <- <-; try discriminate Rx.
    split; [exact A1|exact A2].
  - intros pi l. split; [exact (accept_is_local rv0 pi g g' d0 l eq_refl _ A1 A2)|].
    exact (objection_is_local rv0 pi g g' d0 l eq_refl _ R1 X).
Qed.
(* An objection replaced by another objection, after which C signs one more Reject. The negative reports of C are
   not the same, and nothing is asked of them: C has no Accept in this history. *)
Example LOC_replaced_by_an_objection : let g := reg2 [rejA; conC; supersede 5 E 1 3] in
  let g' := reg2 [rejA; conC; supersede 5 E 1 3; says 6 7 C Reject] in
  exists rp a, rejA = RowR 2 rp /\ conC = RowR 2 a /\
  (exists w e, Named g w e rp /\ ec_act (ev_core e) = Supersede (repid a)) /\
  ~ SameBy g g' d0 (rc_reviewer (rep_core a)) /\ NegOn rv0 (policy ABC) g d0 l0 rp /\
  forall pi l, NegOn rv0 pi g' d0 l rp <-> NegOn rv0 pi g d0 l rp.
Proof.
  intros g g'. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
  split; [do 2 eexists; split; [split; [do 2 right; left; reflexivity|reflexivity]|reflexivity]|].
  split; [|split; [in_negs|]].
  - intro H. eassert (In (RowR 6 _) (reg_rows g)) as Q
      by (refine (proj1 (H 6 _ _ _ _) _); [| | |do 3 right; left; reflexivity]; (reflexivity || discriminate)).
    destruct Q as [Q|[Q|[Q|[]]]]; discriminate Q.
  - intros pi l. apply (objection_is_local rv0 pi g g' d0 l eq_refl).
    + split; [intro w|intros w e T]; unfold g, g'; cbn [reg_rows reg2 In]; split; intro H;
        repeat destruct H as [H|H]; try (rewrite <- H; tauto); try contradiction; try discriminate H; tauto.
    + intros w e x [I _] Ac [w' J] V. exfalso.
      assert (repid x = mkId 3) as Rx.
      { destruct I as [I|[I|[I|[]]]]; try discriminate I. injection I as <- <-. injection Ac as Ac. now symmetry. }
      destruct J as [J|J]; repeat destruct J as [J|J]; try discriminate J; try contradiction;
        injection J as <- <-; discriminate.
Qed.
Example SET_premise : let rows := rev replaced ++ replaced in
  (forall x, In x rows <-> In x replaced) /\ rows <> replaced /\
  forall g, In g [reg2 rows; reg2 replaced] ->
    Status rv0 (policy ABC) (Some g) cc_a 10 (Admitted_as (Reviewed [(mkId 50, mkId 2)])).
Proof.
  cbv zeta. split; [intro x; rewrite in_app_iff, <- in_rev; tauto|]. split; [discriminate|].
  intros g [<-|[<-|[]]]; by_status.
Qed.

(* ---------- PART, for the claim and for the unit ---------- *)
Definition whole : Registry := reg2 (replaced ++ [about_other accC; withdraw 5 E 9]).
Example PART_premise : Part whole (reg2 replaced) d0 /\
  (forall i tr cc, Releases (gate_a p0 (env_b ABC 10) unit_a) i tr cc ->
    Part whole (reg2 replaced) (rv_claim rv0 cc)) /\ reg_rows (reg2 replaced) <> reg_rows whole.
Proof.
  assert (Part whole (reg2 replaced) d0) as P.
  { split; [reflexivity|]. split; [reflexivity|]. split; [intros x I; apply in_app_iff; now left|].
    intros x I C. apply in_app_iff in I. destruct I as [I|[<-|[<-|[]]]]; [exact I|discriminate C|].
    exfalso. destruct C as (w & rp & I & _ & T). cbn [reg_rows whole reg2 app In replaced] in I.
    repeat destruct I as [I|I]; try discriminate I; try contradiction; injection I as <- <-; discriminate T. }
  split; [exact P|]. split; [|discriminate]. intros i tr cc R. apply released_cc in R as ->. exact P.
Qed.

(* ---------- CONS (1) with reports, T4_b with a report on another translation ---------- *)
Example CONS_1_premise : let g := reg2 [about_other rejA; about_other accB] in
  NoReports rv0 g (gate_a p0 (env_b ABC 10) unit_a) /\
  gate_b p0 rv0 (env_b ABC 10) (Some g) unit_a = iota (gate_a p0 (env_b ABC 10) unit_a).
Proof.
  cbv zeta. match goal with |- ?P /\ _ => assert P as N end.
  { apply no_reports. intros w rp [H|[H|[]]]; injection H as <- <-; discriminate. }
  split; [exact N|]. now apply CONS_1.
Qed.
Example T4_b_other_premise : let cc' := cc_of_span test_rev 4 4 source in
  let r := mkReport (mkId 9) (mkReportCore (rv_claim rv0 cc') l0 (mkId 3) (mkId 50) (mkId 13) Accept 1 40
    (mkId 0)) [byte1] in
  cc' <> cc_a /\ rv_claim rv0 cc_a <> rv_claim rv0 cc' /\
  translation_of (release ABC (rows_of [accB; RowR 2 r]) body 10) = ("Reviewed"%string, ([2], 14)).
Proof.
  cbv zeta. split; [intro H; apply (f_equal cc_aoff) in H; discriminate H|]. split; [discriminate|].
  vm_compute. reflexivity.
Qed.

(* ---------- ACT, LAST, RECV and CHAIN ---------- *)
(* Three revisions. The second adds the reviewer 4 and the editor 7 and revokes the key of C, then admits a
   Reject of 4. In the third the entry of A ends, and the editor 5 withdraws the first report. *)
Module S := ExamplesS8.
Definition by_4 : RegRow := RowR 9 (S.rep 58 2 4 50 Reject 5 40).
Definition off_1 : RegRow := RowE 10 (S.act 5 S.rej_1 Withdraw).
Definition pi_1 := S.pol 1 S.three_reviewers.
Definition g_1 := S.reg 1 [S.full 5] S.two.
Definition pi_2 := S.pol 2 (S.two_reviewers ++ [S.ent 3 50 Any 0 100 (Some 0); S.ent 4 50 Any 5 100 None]).
Definition editors_2 := [S.full 5; S.ent 7 50 Any 5 100 None].
Definition g_2 := S.reg 2 editors_2 (S.two ++ [by_4]).
Definition pi_3 := S.pol 3 (S.ent 1 50 Any 0 50 None :: tl (auth pi_2)).
Definition g_3 := S.reg 3 editors_2 (S.two ++ [by_4; off_1]).
Lemma row_step pi g x : reg_ppid g = policy_id pi -> joinsb scheme0 sum_hash 1 S.rv_s pi g x = true ->
  Step scheme0 sum_hash 1 S.rv_s pi g pi (with_row g x).
Proof. intros P J. apply a_row; [exact P|]. now apply joinsb_ref. Qed.
Lemma list_step pi g pi' g' : reg_ppid g' = policy_id pi' -> reg_rows g' = reg_rows g ->
  one_ownerb (auth pi' ++ reg_editors g') = true -> s7b (reg_rows g) (auth pi) (auth pi') = true ->
  s7b (reg_rows g) (reg_editors g) (reg_editors g') = true -> Step scheme0 sum_hash 1 S.rv_s pi g pi' g'.
Proof.
  intros P R O A E. apply the_lists; [exact P|now apply one_ownerb_ref|exact R|now apply s7b_ref|now apply s7b_ref].
Qed.
Example RECV_premise : PairFits scheme0 sum_hash 1 S.rv_s 4 pi_1 g_1 /\
  Reachable scheme0 sum_hash 1 S.rv_s pi_1 g_1 pi_3 g_3 /\ By 10 g_3 /\
  PairFits scheme0 sum_hash 1 S.rv_s 10 pi_3 g_3.
Proof.
  split; [apply fitsb_ref; vm_compute; reflexivity|].
  match goal with |- ?P /\ ?Q /\ _ => assert P as R; [|assert Q as B; [|split; [exact R|split; [exact B|]]]] end.
  - apply one_more with pi_3 (S.reg 3 editors_2 (S.two ++ [by_4])).
    + apply one_more with pi_2 g_2.
      * apply one_more with pi_2 (S.reg 2 editors_2 S.two).
        -- apply one_more with pi_1 g_1; [apply the_same|]. apply list_step; vm_compute; reflexivity.
        -- apply (row_step pi_2 (S.reg 2 editors_2 S.two) by_4); vm_compute; reflexivity.
      * apply list_step; vm_compute; reflexivity.
    + apply (row_step pi_3 (S.reg 3 editors_2 (S.two ++ [by_4])) off_1); vm_compute; reflexivity.
  - intros x I. apply Nat.leb_le. revert x I. apply Forall_forall. repeat constructor.
  - apply (later_pair_is_received _ _ _ _ 4 10 pi_1 g_1); [apply fitsb_ref; vm_compute; reflexivity|exact R|exact B].
Qed.
Example CHAIN_premise : Continues pi_1 g_1 pi_2 g_2 /\ Continues pi_2 g_2 pi_3 g_3 /\ ~ Continues pi_2 g_2 pi_1 g_1.
Proof.
  split; [|split]; [apply continuesb_ref; vm_compute; reflexivity..|].
  intro H. apply continuesb_ref in H. vm_compute in H. discriminate H.
Qed.
(* A published pair with an objection in force. *)
Example ACT_premise : let r := r_w1 sum_hash in let g := registry_w sum_hash [RowR 1 r] in
  Published scheme0 sum_hash 1 (rv_w sum_hash) (env_policy (env_w2 sum_hash)) g /\
  PairFits scheme0 sum_hash 1 (rv_w sum_hash) 1 (env_policy (env_w2 sum_hash)) g /\
  In (RowR 1 r) (reg_rows g) /\ rc_verdict (rep_core r) <> Accept.
Proof.
  cbv zeta. destruct (witness_is_published [RowR 1 (r_w1 sum_hash)]) as (P & B & _); [do 2 right; now left|].
  split; [exact P|]. split; [now apply published_is_received|]. split; [now left|discriminate].
Qed.
(* A rejects, accepts later, and the editor withdraws the Reject. The Accept is dated 4, with the date 3 both
   reports have the same address by this hash. *)
Example LAST_premise : let a := S.rep 58 2 1 50 Accept 4 40 in
  let g := S.reg 1 [S.full 5] [RowR 3 S.rej_1; RowR 5 a; RowE 6 (S.act 5 S.rej_1 Withdraw)] in
  PairFits scheme0 sum_hash 1 S.rv_s 6 (S.pol 1 [S.full 1]) g /\
  AccOn S.rv_s (S.pol 1 [S.full 1]) g (mkId 58) (mkId 2) a /\
  In (RowR 3 S.rej_1) (reg_rows g) /\ rc_reviewer (rep_core S.rej_1) = rc_reviewer (rep_core a).
Proof.
  cbv zeta. split; [apply fitsb_ref; vm_compute; reflexivity|].
  split; [apply accs_ref; vm_compute; left; reflexivity|]. split; [now left|reflexivity].
Qed.

(* ---------- EXIT ---------- *)
(* The key of the only editor is revoked, the Reject of A is in force. The editor 7 and the reviewer 3 come. *)
Definition g_exit : Registry :=
  S.reg 1 [S.ent 5 50 Any 0 100 (Some 0)] [RowR 3 S.rej_1; RowE 4 (S.act 5 S.rej_1 Withdraw)].
Definition pi_exit : Policy := S.pol 1 S.two_reviewers.
Example EXIT_premise : Status S.rv_s pi_exit (Some g_exit) cc0 5 (Withheld review_negative) /\
  exists pi' g' V, Reachable scheme0 sum_hash 1 S.rv_s pi_exit g_exit pi' g' /\
    Status S.rv_s pi' (Some g') cc0 5 (Admitted_as (Reviewed V)) /\ In (mkId 50, repid S.acc_3) V.
Proof.
  split; [by_status|].
  assert (forall Q : RegRow -> bool, forallb Q (reg_rows g_exit) = true ->
    forall x, In x (reg_rows g_exit) -> Q x = true) as Rows by (intros Q; apply forallb_forall).
  apply (the_translation_is_reviewed_again scheme0 sum_hash 1 S.rv_s pi_exit g_exit cc0 5 (mkId 7) (mkId 17) S.acc_3).
  - apply one_ownerb_ref. vm_compute. reflexivity.
  - apply afterb_ref. vm_compute. reflexivity.
  - apply Nat.ltb_lt. reflexivity.
  - apply Nat.ltb_lt. reflexivity.
  - intros e _ _. exists S.one_byte. reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
  - split; reflexivity.
  - reflexivity.
  - intros w r [I|[I|[]]]; [injection I as <- <-|discriminate I]. discriminate.
  - discriminate.
  - intros b [<-|[<-|[<-|[]]]]; split; discriminate.
  - intros x [<-|[<-|[]]]; split; discriminate.
  - intros w r [I|[I|[]]] E; [injection I as <- <-|discriminate I]. vm_compute in E. discriminate E.
  - intros w e [I|[I|[]]] E; [discriminate I|injection I as <- <-]. vm_compute in E. discriminate E.
Qed.

(* ---------- Encoding ---------- *)
(* The values of ExamplesEncB are encodable under their labels, with the address 300 in V, ℓ = 32. *)
Module V := ExamplesEncB.
Definition s32 : Scheme := mkScheme 32.
Lemma by_label m v : dec (labelB_prs s32 m) (enc (labelB_fmt s32 m) v) = Some v -> Enc (labelB_fmt s32 m) v.
Proof. exact (by_reading _ _ v (laws_label_b True s32 m)). Qed.
Example Enc_premise : Enc (labelB_fmt s32 LClaim) V.cc_v /\ Enc (labelB_fmt s32 LReport) (V.core_v Reject) /\
  Enc (labelB_fmt s32 LEvent) (V.event_core_v (Supersede (mkId 7))) /\ Enc (labelB_fmt s32 LNote) [1; 1576] /\
  Enc (labelB_fmt s32 LKey) [byte 1; byte 200] /\ Enc (labelB_fmt s32 LRegistry) V.registry_v /\
  Enc (labelB_fmt s32 (Old LInputRv)) (1, Some (Some V.registry_v)) /\
  Enc (labelB_fmt s32 (Old LTranslation)) (V.trans_v (Reviewed V.pairs_v)) /\
  Enc (labelB_fmt s32 (Old LUnit)) V.unit_v /\
  Forall (Enc (fPair (did s32) (did s32))) V.pairs_v /\ StrictlySorted PairLt V.pairs_v.
Proof.
  do 9 (split; [apply by_label; vm_compute; reflexivity|]). split.
  - repeat (apply Forall_cons; [apply (by_reading _ (pPair (pDid s32) (pDid s32)));
      [apply laws_pair; apply laws_did|vm_compute; reflexivity]|]). apply Forall_nil.
  - unfold V.pairs_v. cbn. unfold PairLt. cbn. intuition lia.
Qed.
(* Two different CC with one address by the hash of the witness: the revision and the provider change places. *)
Example collision_premise : let cc := mkCC (mkId 3) 0 1 [1576] (mkId 2) gs0 (mkId 10) (mkId 4) None in
  HashOk scheme0 sum_hash /\ Enc (fCC scheme0) cc0 /\ Enc (fCC scheme0) cc /\ cc0 <> cc /\
  claim_id scheme0 sum_hash 1 cc0 = claim_id scheme0 sum_hash 1 cc.
Proof.
  cbv zeta. split; [now intro b|].
  do 2 (split; [apply (by_reading _ (labelB_prs scheme0 LClaim) _ (laws_label_b True scheme0 LClaim));
    vm_compute; reflexivity|]).
  split; [intro E; apply (f_equal cc_rev) in E; discriminate E|vm_compute; reflexivity].
Qed.

(* ---------- SIGN ---------- *)
(* A signature of one byte, so the field sig has the same length for every message. *)
Definition short_verify (pk m sg : Bytes) : bool := beqb (sum_hash m) sg.
Example SIGN_premise :
  let pb := mkReviewParams (rv_claim (rv_w sum_hash)) (sig_ok_of scheme0 sum_hash 1 short_verify) in
  HashOk scheme0 sum_hash /\ SigOk scheme0 sum_hash 1 short_verify pb /\
  (forall m, short_verify [byte 2] m (sum_hash m) = true) /\ bounded (length [byte 2]) /\
  (forall m, bounded (length (sig_bytes [byte 2] (sum_hash m)))) /\
  bounded_digest scheme0 (id_nat (rv_claim pb cc0)) /\ NV_SIG_b scheme0 sum_hash 1 pb.
Proof.
  cbv zeta. match goal with |- ?H /\ ?S /\ ?V /\ ?B1 /\ ?B2 /\ ?C /\ _ =>
    assert (H /\ S /\ V /\ B1 /\ B2 /\ C) as (H0 & S0 & V0 & B1' & B2' & C0) end.
  { split; [now intro b|]. split; [apply sig_ok_of_reads_the_field|].
    split; [intro m; now apply beqb_eq|]. split; [apply (small_u64 1), Nat.leb_le; reflexivity|].
    split; [intro m; apply (small_u64 18), Nat.leb_le; reflexivity|]. apply Nat.ltb_lt. vm_compute. reflexivity. }
  do 6 (split; [assumption|]).
  exact (proj2 (proj2 (SIGN_holds _ _ _ _ _ _ _ H0 S0 V0 B1' B2')) C0).
Qed.

(* ---------- TIME and STAB_b ---------- *)
(* Between 10 and the end 13 of the Accept the decision of gate_b is the same, at 13 it is another one. *)
Example STAB_premise : let rv := rows_of [ending 13 2 B Accept] in
  let d t := at_b (release ABC rv body t) 1 in
  (forall b, Ends rv0 (policy ABC) rv cc_a 10 b -> 12 < b) /\
  (exists tr, d 10 = Some (DTb tr) /\ trb_vu tr = 13 /\ trb_st tr = Reviewed [(mkId 50, mkId 2)]) /\
  d 12 = d 10 /\ d 13 <> d 10.
Proof.
  cbv zeta. split; [|split; [|split]].
  - intros b H. assert (10 < b) as L by (destruct H as (? & ? & _ & (_ & L) & ->); exact L).
    apply (ends_ref _ _ _ _ _ _ L) in H. vm_compute in H. destruct H as [<-|[]]. apply Nat.ltb_lt. reflexivity.
  - eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
  - vm_compute. reflexivity.
  - intro E. vm_compute in E. discriminate E.
Qed.

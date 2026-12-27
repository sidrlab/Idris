(* W9. The premises of the theorems are needed: for each of them all the other ones hold and the conclusion is
   false. The different addresses of NV_b (2) are in NonVacuityB.one_address_is_not_enough. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ExamplesA CodecSpec CodecRefl TheoremsEnc GateA
  NonVacuityA ReviewSpec AdmissibleB CodecSpecB RegistrySpec StatementsB ReviewAlg GateB ReviewRefl
  RegistryRefl CodecTypesAlgB CodecTypesReflB TheoremsForce TheoremsStatus NonVacuityB ExamplesB.
Import ListNotations.

Definition reg2 (rows : list RegRow) : Registry := mkRegistry (mkId 2) EF rows.
(* The report rp is in force, or not, by the computation. *)
Ltac in_accs := apply accs_ref; vm_compute; tauto.
Ltac not_in_accs := let H := fresh in intro H; apply accs_ref in H; vm_compute in H; tauto.
Ltac in_negs := apply negs_ref; vm_compute; tauto.
Ltac not_in_negs := let H := fresh in intro H; apply negs_ref in H; vm_compute in H; tauto.
Ltac by_status := apply status_ref; vm_compute; reflexivity.
Ltac not_status := let H := fresh in intro H; apply status_ref in H; vm_compute in H; discriminate H.

(* ---------- ROT ---------- *)
(* A new entry carries the key that has signed the Reject of a person without an entry. The report becomes an
   objection, no key is revoked. *)
Theorem ROT_needs_new_keys : let pi := policy [B] in let pi' := policy [B; window 3 100 A] in
  let g := reg2 [rejA] in
  S7 (reg_rows g) (auth pi) (auth pi') /\ S7 (reg_rows g) (reg_editors g) (reg_editors g) /\
  (forall x, In x (reg_rows g) -> SignedRow rv0 x -> RevK pi' g (row_key x) -> RevK pi g (row_key x)) /\
  (exists rp, NegOn rv0 pi' g d0 l0 rp /\ ~ NegOn rv0 pi g d0 l0 rp) /\
  Status rv0 pi (Some g) cc_a 10 (Admitted_as Unreviewed_b) /\
  Status rv0 pi' (Some g) cc_a 10 (Withheld review_negative).
Proof.
  cbv zeta. split; [apply s7b_ref; reflexivity|]. split; [apply s7b_ref; reflexivity|].
  split; [intros x _ _ (a & I & _ & R); exfalso; apply R; revert I; vm_compute; intuition (subst; reflexivity)|].
  split; [|split; by_status].
  eexists. split; [apply negs_ref; vm_compute; left; reflexivity|not_in_negs].
Qed.
(* The key of B is revoked, there are no new entries. *)
Theorem ROT_needs_no_revocation : let pi := policy ABC in let pi' := policy [A; revoked B; C] in
  let g := reg2 [accB] in
  S7 (reg_rows g) (auth pi) (auth pi') /\ S7 (reg_rows g) (reg_editors g) (reg_editors g) /\
  skipn (length (auth pi)) (auth pi') ++ skipn (length (reg_editors g)) (reg_editors g) = [] /\
  (exists rp, AccOn rv0 pi g d0 l0 rp /\ ~ AccOn rv0 pi' g d0 l0 rp) /\
  Status rv0 pi (Some g) cc_a 10 (Admitted_as (Reviewed [(mkId 50, mkId 2)])) /\
  Status rv0 pi' (Some g) cc_a 10 (Admitted_as Unreviewed_b).
Proof.
  cbv zeta. split; [apply s7b_ref; reflexivity|]. split; [apply s7b_ref; reflexivity|].
  split; [reflexivity|]. split; [|split; by_status].
  eexists. split; [apply accs_ref; vm_compute; left; reflexivity|not_in_accs].
Qed.

(* ---------- TIME ---------- *)
(* 40 is the only end, and the status of 39 does not hold at 40 itself. *)
Theorem TIME_needs_an_earlier_moment : let rv := Some (reg2 [accB]) in let pi := policy ABC in
  (forall b, Ends rv0 pi rv cc_a 39 b <-> b = 40) /\
  Status rv0 pi rv cc_a 39 (Admitted_as (Reviewed [(mkId 50, mkId 2)])) /\
  ~ Status rv0 pi rv cc_a 40 (Admitted_as (Reviewed [(mkId 50, mkId 2)])).
Proof.
  cbv zeta. split; [|split; [by_status|not_status]].
  assert (acc_ends rv0 (policy ABC) (Some (reg2 [accB])) cc_a = [40]) as E by (vm_compute; reflexivity).
  intro b. split.
  - intro H. assert (39 < b) as L by (destruct H as (? & ? & _ & (_ & L) & ->); exact L).
    apply (ends_ref _ _ _ _ _ _ L) in H. rewrite E in H. now destruct H as [<-|[]].
  - intros ->. apply ends_ref; [lia|]. rewrite E. now left.
Qed.

(* ---------- PART ---------- *)
(* The part keeps the reports on the claim and loses the event that names one of them. *)
Theorem PART_needs_the_events : let h := sum_hash in let r := RowR 1 (r_w1 h) in
  let g := registry_w h [r; RowE 1 (answer_w h Withdraw)] in let g' := registry_w h [r] in
  let pi := env_policy (env_w2 h) in
  reg_ppid g' = reg_ppid g /\ reg_editors g' = reg_editors g /\
  (forall x, In x (reg_rows g') -> In x (reg_rows g)) /\
  (forall w rp, In (RowR w rp) (reg_rows g) -> In (RowR w rp) (reg_rows g')) /\
  Status (rv_w h) pi (Some g) cc0 t_w (Admitted_as Unreviewed_b) /\
  Status (rv_w h) pi (Some g') cc0 t_w (Withheld review_negative).
Proof.
  cbv zeta. split; [reflexivity|]. split; [reflexivity|].
  split; [intros x [<-|[]]; now left|].
  split; [intros w rp [E|[E|[]]]; [now left|discriminate E]|]. split; by_status.
Qed.

(* ---------- CONS (1) ---------- *)
Definition unit_a : RawUnit := mkRawUnit [] body.
Lemma released_cc i tr cc : Releases (gate_a p0 (env_b ABC 10) unit_a) i tr cc -> cc = cc_a.
Proof.
  intros (h & items & x & j & q & E & I & D & J & ->).
  assert (gate_a p0 (env_b ABC 10) unit_a = result (DQ (quote0 verified0 28)) (DT (trans0 test_provider 14)))
    as G by (vm_compute; reflexivity).
  rewrite G in E. injection E as <- <-.
  destruct i as [|[|[|i]]]; [injection I as <-; discriminate D| |injection I as <-; discriminate D|
    destruct i; discriminate I].
  injection I as <-. injection D as <-. destruct j as [|[|[|j]]]; [|discriminate J|discriminate J|
    destruct j; discriminate J]. injection J as <-. vm_compute. reflexivity.
Qed.
Lemma no_reports rows : (forall w rp, In (RowR w rp) rows -> rc_claim (rep_core rp) <> d0) ->
  forall id, NoReports rv0 (mkRegistry id EF rows) (gate_a p0 (env_b ABC 10) unit_a).
Proof. intros H id i tr cc w rp R I E. apply released_cc in R as ->. exact (H w rp I E). Qed.
Theorem CONS_1_needs_the_policy : let g := mkRegistry (mkId 1) EF [about_other accB] in
  NoReports rv0 g (gate_a p0 (env_b ABC 10) unit_a) /\ reg_ppid g <> policy_id (env_policy (env_b ABC 10)) /\
  gate_b p0 rv0 (env_b ABC 10) (Some g) unit_a <> iota (gate_a p0 (env_b ABC 10) unit_a).
Proof.
  cbv zeta. split; [apply no_reports; intros w rp [E|[]]; injection E as <- <-; discriminate|].
  split; [discriminate|]. intro E. vm_compute in E. discriminate E.
Qed.
Theorem CONS_1_needs_no_reports : let g := reg2 [accB] in
  reg_ppid g = policy_id (env_policy (env_b ABC 10)) /\
  gate_b p0 rv0 (env_b ABC 10) (Some g) unit_a <> iota (gate_a p0 (env_b ABC 10) unit_a).
Proof. split; [reflexivity|]. intro E. vm_compute in E. discriminate E. Qed.

(* ---------- ENC_b ---------- *)
(* ℓ = 1. The Accept of B has the address 300, the gate does not compare it with the body, and V has it. *)
Definition a_300 : Report := let a := a_w2 sum_hash in mkReport (mkId 300) (rep_core a) (rep_sig a).
Definition ids_of (U : UnitB) : list nat := match at_b U 1 with
  | Some (DTb tr) => match trb_st tr with Reviewed V => map (fun x => id_nat (snd x)) V | _ => [] end
  | _ => [] end.
Theorem ENC_b_needs_the_registry : let h := sum_hash in let g := registry_w h [RowR 1 a_300] in
  let u := unit_T [byte 1] [byte 0] in let U := gate_b P0 (rv_w h) (env_w2 h) (Some g) u in
  Premises P0 (env_w2 h) u /\ ~ Enc (fRegistry scheme0) g /\ ids_of U = [300] /\ ~ Enc (fUnitB scheme0) U.
Proof.
  cbv zeta. split; [exact (proj1 witness_is_encodable)|].
  split; [|split; [vm_compute; reflexivity|]].
  - intro E. pose proof (dec_c1 _ _ (proj1 (laws_registry True scheme0) I) _ E) as D.
    apply (f_equal (option_map (fun g => map (fun x => match x with RowR _ r => id_nat (repid r) | _ => 0 end)
      (reg_rows g)))) in D. vm_compute in D. discriminate D.
  - intro E. pose proof (dec_c1 _ _ (proj1 (laws_unit_b True scheme0) I) _ E) as D.
    apply (f_equal (option_map ids_of)) in D. vm_compute in D. discriminate D.
Qed.

(* ---------- NV_b (1) ---------- *)
(* sig_ok accepts only an Accept that is dated after t = 1. B signs such an Accept with every other property
   of Acc(cc₀,t), but no published registry gives the status Reviewed. *)
Definition rv_late : ReviewParams := let b := rv_w sum_hash in mkReviewParams (rv_claim b)
  (fun k x s => rv_sig_ok b k x s && match x with BodyR c => rc_iss c =? 2 | BodyE _ => false end).
Definition a_late : Report :=
  let c := let c := rep_core (a_w2 sum_hash) in mkReportCore (rc_claim c) (rc_tlang c) (rc_reviewer c)
    (rc_proto c) (rc_key c) Accept 2 (rc_exp c) (rc_why c) in
  mkReport (report_id scheme0 sum_hash 1 c) c (signature_w 2 (BodyR c)).
Theorem NV_b_needs_the_date : let e := env_w2 sum_hash in let u := unit_T [byte 1] [byte 0] in
  let c := rep_core a_late in
  Releases (gate_a P0 e u) 1 tr_w cc0 /\ SignedR scheme0 sum_hash 1 rv_late a_late /\
  rc_claim c = rv_claim rv_late cc0 /\ Accepts (cc_tlang cc0) a_late /\ env_t e < rc_exp c /\
  rc_iss c = env_t e + 1 /\
  forall id L g tr V, let pi := reissue (env_policy e) id L in
    PublishedBy scheme0 sum_hash 1 rv_late (env_t e) pi g ->
    at_b (gate_b P0 rv_late (with_policy e pi) (Some g) u) 1 = Some (DTb tr) -> trb_st tr <> Reviewed V.
Proof.
  cbv zeta. split; [exact witness_releases|].
  split; [split; [apply (by_reading _ (pReport scheme0)); [apply laws_report|]|split]; vm_compute; reflexivity|].
  split; [reflexivity|]. split; [now split|]. split; [apply Nat.ltb_lt; reflexivity|]. split; [reflexivity|].
  intros id L g tr V P R S.
  assert (exists a, SignedAccept scheme0 sum_hash 1 rv_late cc0 (env_t (env_w2 sum_hash)) a) as (a & A).
  { apply (reviewed_is_reachable P0 rv_late sum_hash 1 _ _ 1 tr_w cc0 witness_releases).
    exists id, L, g, tr, V. exact (conj P (conj R S)). }
  destruct A as ((_ & _ & O) & _ & (Ac & _) & (I & _)). unfold rv_late in O. cbn [rv_sig_ok] in O.
  apply andb_true_iff in O. destruct O as [_ O]. apply Nat.eqb_eq in O.
  change (env_t (env_w2 sum_hash)) with 1 in I. lia.
Qed.

(* ---------- The second consequence of T4_b ---------- *)
(* One claim for all translations. The Accept of B on the claim of cc_b stands behind the status of cc_a. *)
Definition rv_const : ReviewParams := mkReviewParams (fun _ => d0) (rv_sig_ok rv0).
Definition cc_b : CC := canonT (quote0 verified0 28) record0 [].
Theorem T4_b_needs_no_collision : let e := env_b ABC 10 in let g := reg2 [accB] in
  exists tr w rp, let U := gate_b p0 rv_const e (Some g) unit_a in
  ReleasesB U 1 tr cc_a /\ trb_st tr = Reviewed [(mkId 50, mkId 2)] /\
  cc_b <> cc_a /\ rv_claim rv_const cc_a = rv_claim rv_const cc_b /\
  In (RowR w rp) (reg_rows g) /\ rc_claim (rep_core rp) = rv_claim rv_const cc_b /\
  Stands rv_const (env_policy e) cc_a (env_t e) g w rp.
Proof.
  cbv zeta. do 3 eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - eexists _, _, _, 0, _. split; [vm_compute; reflexivity|]. repeat (split; [reflexivity|]). vm_compute. reflexivity.
  - reflexivity.
  - intro E. apply (f_equal cc_segs) in E. discriminate E.
  - reflexivity.
  - now left.
  - reflexivity.
  - assert (ValidAcc rv_const (policy ABC) cc_a 10 (reg2 [accB]) (match accB with RowR _ rp => rp | _ => a_300 end))
      as W by (split; [in_accs|apply Nat.ltb_lt; reflexivity]).
    apply stands_is_valid in W. destruct W as [w W]. pose proof W as [[[E|[]] _] _]. injection E as <-. exact W.
Qed.

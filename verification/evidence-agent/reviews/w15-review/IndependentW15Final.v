(* SPDX-License-Identifier: MPL-2.0 *)
(* Final review of W15, part 1, candidate e5534805eba74fda41c5412193813d5a87adf67c. Built on the
   modules of the candidate, outside the repository. What the goals U1, U2 and R6 give together,
   said with the conditions of A1-r5 (WF_K, WF_Policy, Fresh, WF_unit, AdmQ) and without
   GateA.gate_a:
   1. which unit Rust returns for every input: the refusal of the first step of G1-G6 that fails,
      or a unit whose items answer those of the skeleton in number, order, number of item and
      kind, a quote being given exactly when an admissible one exists;
   2. these answers exclude one another, so the theorem names one answer;
   3. the value of Rust is determined by the answer of the model;
   4. the premises about widths are needed: U1 without either is false. hash_bytes_needed and
      utf8len_needed of IndependentW15.v give the counterexamples at some k; here k is at least
      enough_gate, as U1 asks, and the other premises hold;
   5. texts_fit holds whenever the texts fit into Vec<char> of Rust, 4 bytes a scalar and at most
      isize::MAX bytes: the premise costs a caller nothing;
   6. kid_agrees is needed as well: with another kid every released unit is wrong.
   Paths as in reviews/w15/reproduce.sh. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types TextSpec PolicyTypes W2Types ManifestSpec ManifestAlg ManifestRefl
  PolicySpec PolicyAlg PolicyRefl InputSpec InputAlg InputRefl AdmissibleA GateA GateAComplete.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs ReprAdmitQ GoalsAdmitQ ReprAdmitQProofs ReprGateA GoalsGateA
  ReprGateAProofs GateProofs UnitProofs.
Require IndependentW15.

(*** 1. The answer in the words of A1-r5 *)

(* The answer i to the item s of the skeleton, Def. 9.1 and 11.1: a quote is given exactly when an
   admissible one exists, and it is that one. Which reason a refused quote names is not said here:
   A1-r5 has it in the steps of Def. 10.2 only. *)
Definition answers_item p m pi c (t : idris_core_Time_t) (s : gate_SkeletonItem_t)
    (i : gate_ReleaseItem_t) : Prop :=
  match s, i with
  | Gate_SkeletonItem_Quote q, Gate_ReleaseItem_Quote pid d =>
      pid = q.(admit_QuoteItem_pid) /\
      forall q', AdmissibleA.AdmQ p (absM m) (absP pi) (absC c) (num t) (absItem q) q' <->
        exists o, d = Core_result_Result_Ok o /\ absQ o = q'
  | Gate_SkeletonItem_Unknown pid tag _, Gate_ReleaseItem_Unknown pid' tag' =>
      pid' = pid /\ tag' = tag
  | _, _ => False
  end.

(* G1-G6 of Def. 10.4: the reason is that of the first step that fails. G5 cannot fail. *)
Inductive specified (p : W2Types.GateParams) (kid : idris_core_Digest_t)
    (m : manifest_Manifest_t) (pi : policy_Policy_t) (c : admit_RequestContext_t)
    (t : idris_core_Time_t) : option gate_Skeleton_t -> gate_ReleaseUnit_t -> Prop :=
| no_skeleton : specified p kid m pi c t None
    (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_MalformedUnit)
| no_snapshot sk :
    ~ ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
    specified p kid m pi c t (Some sk) (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot)
| no_policy sk :
    ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
    ~ PolicySpec.WF_Policy (W2Types.gp_scheme p) (absP pi) ->
    specified p kid m pi c t (Some sk) (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidPolicy)
| not_fresh sk :
    ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
    PolicySpec.WF_Policy (W2Types.gp_scheme p) (absP pi) ->
    ~ PolicySpec.Fresh (absP pi) (num t) ->
    specified p kid m pi c t (Some sk) (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_StalePolicy)
| no_unit sk :
    ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
    PolicySpec.WF_Policy (W2Types.gp_scheme p) (absP pi) ->
    PolicySpec.Fresh (absP pi) (num t) ->
    ~ InputSpec.WF_unit (W2Types.gp_scheme p) (W2Types.gp_nmax p) (absSk sk) ->
    specified p kid m pi c t (Some sk) (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidUnit)
| a_unit sk l :
    AdmissibleA.AdmUnit p (absM m) (absP pi) (absC c) (num t) (absSk sk) ->
    Forall2 (answers_item p m pi c t) (alloc_vec_Vec_to_list sk.(gate_Skeleton_items))
      (alloc_vec_Vec_to_list l) ->
    specified p kid m pi c t (Some sk) (Gate_ReleaseUnit_Released {|
      gate_UnitHeader_uid := sk.(gate_Skeleton_uid);
      gate_UnitHeader_kid := kid;
      gate_UnitHeader_ppid := pi.(policy_Policy_pid);
      gate_UnitHeader_c := c;
      gate_UnitHeader_at := t;
    |} l).

(* What T4c_Q_iff of the model says of the items, read back to Rust. *)
Lemma items_answer p m pi c t (sk : list gate_SkeletonItem_t) : forall l,
  map (fun i => (W2Types.item_pid i, W2Types.item_kind i)) (map absOut l) =
    map (fun s => (InputSpec.pid s, InputSpec.kind s)) (map absSItem sk) ->
  (forall i item s, nth_error (map absOut l) i = Some item ->
    nth_error (map absSItem sk) i = Some s ->
    match s with
    | W2Types.SQ _ _ _ _ _ => forall q, W2Types.item_dec item = W2Types.DQ q <->
        AdmissibleA.AdmQ p (absM m) (absP pi) (absC c) (num t) s q
    | _ => True
    end) ->
  Forall2 (answers_item p m pi c t) sk l.
Proof.
  induction sk as [|s sk IH]; intros [|i l] Kinds Items; try discriminate Kinds; constructor.
  - pose proof (Items 0 _ _ eq_refl eq_refl) as Q.
    pose proof (f_equal (fun x => hd_error x) Kinds) as Head. cbn in Head.
    destruct s as [q|pid tag body], i as [pid' d|pid' tag']; cbn in Head; try discriminate Head.
    + injection Head as Pid. split; [exact (num_inj _ _ Pid)|]. cbn in Q.
      intro q'. rewrite <- (Q q'). split.
      * intro D. destruct d as [o|w]; [|discriminate D]. injection D as D. exists o. auto.
      * intros (o & -> & <-). reflexivity.
    + injection Head as Pid Tag. split; apply num_inj; assumption.
  - apply IH; [exact (f_equal (@tl _) Kinds)|]. intro i'. exact (Items (S i')).
Qed.

Theorem the_answer_is_the_specified_one : forall G (inst : boundary_Graphemes_t G) g p n_max kid m
    pi c t sk u,
  gate_premises inst g p n_max kid m -> decoded p u sk ->
  exists r, specified p kid m pi c t sk r /\
    forall k, enough_gate m pi sk <= k -> gate_gate_a inst k g n_max kid m pi c t sk = Ok r.
Proof.
  intros G inst g p n_max kid m pi c t sk u Premises Dec.
  destruct (U1_holds G inst g p n_max kid m pi c t sk Premises) as (r & Model & Run).
  exists r. split; [|exact Run]. specialize (Model [] [] u Dec).
  assert (Out : forall h l, r = Gate_ReleaseUnit_Released h l ->
    GateA.gate_a p (env m pi [] [] c t) u =
      W2Types.UnitOk (absHeader h) (map absOut (alloc_vec_Vec_to_list l))).
  { intros h l ->. symmetry. exact Model. }
  pose proof (U2_holds G inst g p n_max kid m pi c t sk [] [] u _ r Premises Dec (le_n _)
    (Run _ (le_n _))) as Adm.
  destruct Premises as (_ & Kid & _ & _ & D32).
  unfold GateA.gate_a in Model. unfold decoded in Dec. rewrite Dec in Model.
  destruct sk as [sk|]; cbn [option_map] in Model.
  2: { apply (R6_unit_holds r (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_MalformedUnit)) in Model.
       subst r. constructor. }
  unfold GateA.preflight in Model.
  cbn [env W2Types.env_m W2Types.env_policy W2Types.env_c W2Types.env_t] in Model.
  destruct (ManifestAlg.wf_K _ _ _) eqn:K; cbn [negb] in Model.
  2: { apply (R6_unit_holds r (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot))
         in Model.
       subst r. constructor. rewrite <- ManifestRefl.L3_5, K. discriminate. }
  apply ManifestRefl.L3_5 in K.
  destruct (PolicyAlg.wf_policy _ _) eqn:P; cbn [negb] in Model.
  2: { apply (R6_unit_holds r (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidPolicy)) in Model.
       subst r. constructor; [exact K|]. rewrite <- PolicyRefl.L5_4, P. discriminate. }
  apply PolicyRefl.L5_4 in P.
  destruct (PolicyAlg.fresh _ _) eqn:F; cbn [negb] in Model.
  2: { apply (R6_unit_holds r (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_StalePolicy)) in Model.
       subst r. constructor; [exact K|exact P|]. rewrite <- PolicyRefl.L5_6, F. discriminate. }
  apply PolicyRefl.L5_6 in F.
  rewrite (proj2 (Gat3_holds _ D32) c) in Model. cbn [negb] in Model.
  destruct (InputAlg.wf_unit _ _ _) eqn:U; cbn [negb] in Model.
  2: { apply (R6_unit_holds r (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidUnit)) in Model.
       subst r. constructor; [exact K|exact P|exact F|].
       rewrite <- InputRefl.L7_1, U. discriminate. }
  destruct r as [h l|w]; [|destruct w; discriminate Model].
  destruct (Adm _ _ eq_refl) as (sk' & Dec' & Unit & H & Kinds & _).
  rewrite Dec in Dec'. injection Dec' as <-.
  pose proof (fun i id ev off len pr => GateAComplete.T4c_Q_iff p (env m pi [] [] c t) u _ _ _
    i id ev off len pr Dec Unit (Out _ _ eq_refl)) as Items.
  cbn [env W2Types.env_m W2Types.env_policy W2Types.env_c W2Types.env_t] in *.
  replace h with {|
    gate_UnitHeader_uid := sk.(gate_Skeleton_uid);
    gate_UnitHeader_kid := kid;
    gate_UnitHeader_ppid := pi.(policy_Policy_pid);
    gate_UnitHeader_c := c;
    gate_UnitHeader_at := t;
  |} by (apply absHeader_inj; rewrite H, <- Kid; reflexivity).
  apply a_unit; [exact Unit|]. apply items_answer; [exact Kinds|].
  intros i item s I S. destruct s as [id ev off len pr| |]; [|exact Logic.I|exact Logic.I].
  destruct (Items i id ev off len pr S) as (x & X & Q). rewrite I in X. injection X as <-. exact Q.
Qed.
Print Assumptions the_answer_is_the_specified_one.

(*** 2. One answer, not a set of answers *)

Theorem a_refusal_excludes_the_others : forall p kid m pi c t sk w r,
  specified p kid m pi c t sk (Gate_ReleaseUnit_Withheld w) ->
  specified p kid m pi c t sk r -> r = Gate_ReleaseUnit_Withheld w.
Proof.
  intros p kid m pi c t sk w r W R.
  inversion W; subst; inversion R; subst; try reflexivity;
    repeat match goal with H : AdmissibleA.AdmUnit _ _ _ _ _ _ |- _ =>
      destruct H as (? & ? & ? & ? & ?) end; contradiction.
Qed.
Print Assumptions a_refusal_excludes_the_others.

(*** 3. The model determines the value of Rust, not only its image *)

Theorem the_model_determines_the_value : forall G (inst : boundary_Graphemes_t G) g p n_max kid m pi
    c t sk h o u k r,
  gate_premises inst g p n_max kid m -> decoded p u sk -> enough_gate m pi sk <= k ->
  absUnit r = GateA.gate_a p (env m pi h o c t) u ->
  gate_gate_a inst k g n_max kid m pi c t sk = Ok r.
Proof.
  intros G inst g p n_max kid m pi c t sk h o u k r Premises Dec Kk Model.
  destruct (U1_holds G inst g p n_max kid m pi c t sk Premises) as (r' & Model' & Run).
  rewrite (Run k Kk). f_equal. apply R6_unit_holds. rewrite (Model' h o u Dec).
  symmetry. exact Model.
Qed.
Print Assumptions the_model_determines_the_value.

(*** 4. U1 without a premise about widths *)

(* U1 with `rest` in the place of its last two premises. *)
Definition U1_with (rest : W2Types.GateParams -> manifest_Manifest_t -> Prop) : Prop :=
  forall G (inst : boundary_Graphemes_t G) g p n_max kid m pi c t sk,
  graphemes_agree inst g (W2Types.gp_gbw p) -> kid_agrees p kid m ->
  num n_max = W2Types.gp_nmax p -> rest p m ->
  exists r,
    (forall h o u, decoded p u sk -> absUnit r = GateA.gate_a p (env m pi h o c t) u) /\
    forall k, enough_gate m pi sk <= k -> gate_gate_a inst k g n_max kid m pi c t sk = Ok r.
Lemma U1_with_both : U1_with (fun p m => texts_fit m /\ digests_agree (W2Types.gp_scheme p)).
Proof.
  intros G inst g p n_max kid m pi c t sk A K N [T D]. apply U1_holds.
  exact (conj A (conj K (conj N (conj T D)))).
Qed.

Import IndependentW15(case_m, case_p, case_pi, case_c, case_sk, case_u, case_g, case_answer,
  none, D).

(* The case of IndependentW15.v: Rust releases a unit, the model answers invalid_snapshot. *)
Lemma a_case rest hash label : rest (case_p hash) (case_m label) ->
  (exists h l, case_answer (case_m label) 50 = Ok (Gate_ReleaseUnit_Released h l)) ->
  GateA.gate_a (case_p hash) (env (case_m label) case_pi [] [] case_c 50%u64) case_u =
    W2Types.UnitW W2Types.invalid_snapshot ->
  ~ U1_with rest.
Proof.
  intros Rest (h & l & Rust) Model U1.
  destruct (U1 _ case_g tt (case_p hash) 3%u64 (D 2) (case_m label) case_pi case_c 50%u64
    (Some case_sk)) as (r & Same & Run); [intros win sot eot j _; reflexivity|
    vm_compute; reflexivity|vm_compute; reflexivity|exact Rest|].
  specialize (Same [] [] case_u eq_refl). specialize (Run 50).
  unfold case_answer in Rust. rewrite Rust in Run. rewrite Model in Same.
  assert (E : Ok (Gate_ReleaseUnit_Released h l) = Ok r) by
    (apply Run, Nat.leb_le; vm_compute; reflexivity).
  injection E as <-. discriminate Same.
Qed.

Theorem U1_needs_32_bytes : ~ U1_with (fun _ m => texts_fit m).
Proof.
  apply (a_case _ 0 none).
  - split; intros x [<-|[]]; [split; [|split]|]; apply ManifestRefl.num_b_ref; vm_compute;
      reflexivity.
  - do 2 eexists. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Print Assumptions U1_needs_32_bytes.

Theorem U1_needs_texts_fit : ~ U1_with (fun p _ => digests_agree (W2Types.gp_scheme p)).
Proof.
  destruct IndependentW15.label_exists as [v Big]. apply (a_case _ 32 v).
  - reflexivity.
  - do 2 eexists. vm_compute. reflexivity.
  - unfold GateA.gate_a, GateA.preflight. cbn [case_p W2Types.gp_dec_sk env W2Types.env_m].
    enough (H : ManifestAlg.wf_K (W2Types.gp_scheme (case_p 32)) (W2Types.gp_gbw (case_p 32))
      (absM (case_m v)) = false) by (rewrite H; reflexivity).
    apply not_true_iff_false. intro H. apply ManifestRefl.L3_5 in H.
    destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A).
    rewrite Forall_forall in A.
    destruct (A (absA (IndependentW15.case_anchor v)) (or_introl eq_refl))
      as (_ & _ & _ & _ & _ & _ & (_ & B & _) & _).
    exact (Big B).
Qed.
Print Assumptions U1_needs_texts_fit.

(*** 5. In Rust texts_fit always holds *)

Definition in_rust (v : alloc_vec_Vec char) : Prop :=
  (4 * Z.of_nat (length (alloc_vec_Vec_to_list v)) <= 2 ^ 63 - 1)%Z.

Lemma utf8len_le : forall x, TextSpec.utf8len x <= 4 * length x.
Proof.
  induction x as [|c x IH]; [apply le_n|]. cbn [TextSpec.utf8len length].
  assert (TextSpec.u8 c <= 4) by
    (unfold TextSpec.u8;
     repeat match goal with |- context[if ?b then _ else _] => destruct b end; lia).
  lia.
Qed.

Lemma text_bounded v : in_rust v -> TextSpec.bounded (TextSpec.utf8len (absText v)).
Proof.
  unfold in_rust, TextSpec.bounded, TextSpec.bounded_width. intro R. apply Nat2Z.inj_lt.
  rewrite Nat2Z.inj_pow. pose proof (utf8len_le (absText v)) as L.
  assert (N : length (absText v) = length (alloc_vec_Vec_to_list v)) by apply length_map.
  rewrite N in L.
  change (Z.of_nat 2 ^ Z.of_nat 64)%Z with 18446744073709551616%Z.
  change (2 ^ 63 - 1)%Z with 9223372036854775807%Z in R. lia.
Qed.

Theorem texts_fit_in_rust : forall m,
  (forall e, In e (alloc_vec_Vec_to_list m.(manifest_Manifest_entries)) ->
    in_rust e.(manifest_Entry_txt) /\ in_rust e.(manifest_Entry_cl) /\
    in_rust e.(manifest_Entry_cr)) ->
  (forall a, In a (alloc_vec_Vec_to_list m.(manifest_Manifest_anchors)) ->
    in_rust a.(manifest_Anchor_label)) ->
  texts_fit m.
Proof.
  intros m E A. split.
  - intros x X. apply in_map_iff in X as (e & <- & X). destruct (E e X) as (T & L & R).
    exact (conj (text_bounded _ T) (conj (text_bounded _ L) (text_bounded _ R))).
  - intros x X. apply in_map_iff in X as (a & <- & X). exact (text_bounded _ (A a X)).
Qed.
Print Assumptions texts_fit_in_rust.

(*** 6. With a wrong kid every released unit is wrong *)

Theorem kid_needed : forall G (inst : boundary_Graphemes_t G) k g p n_max kid m pi c t sk h l e u,
  ~ kid_agrees p kid m -> W2Types.env_m e = absM m ->
  gate_gate_a inst k g n_max kid m pi c t sk = Ok (Gate_ReleaseUnit_Released h l) ->
  absUnit (Gate_ReleaseUnit_Released h l) <> GateA.gate_a p e u.
Proof.
  intros G inst k g p n_max kid m pi c t sk h l e u Kid M Run Model. apply Kid. unfold kid_agrees.
  assert (H : h.(gate_UnitHeader_kid) = kid).
  { unfold gate_gate_a in Run. destruct sk as [sk|]; [|discriminate Run].
    destruct (snapshot_well_formed _ _ _ _) as [[]|]; cbn [bind] in Run; try discriminate Run.
    destruct (gate_valid_policy _ _) as [[]|]; cbn [bind] in Run; try discriminate Run.
    destruct (page_contains _ _ _) as [[]|]; cbn [bind] in Run; try discriminate Run.
    destruct (gate_valid_skeleton _ _ _) as [[]|]; cbn [bind] in Run; try discriminate Run.
    destruct (gate_decide _ _ _ _ _ _ _ _ _); cbn [bind] in Run; [|discriminate Run].
    injection Run as <- _. reflexivity. }
  unfold GateA.gate_a in Model. destruct (W2Types.gp_dec_sk _ _); [|discriminate Model].
  destruct (GateA.preflight _ _ _ _ _ _); [discriminate Model|].
  pose proof (f_equal (fun x => match x with
    | W2Types.UnitOk h _ => W2Types.h_kid h | _ => absDigest kid end) Model) as E.
  cbn in E. rewrite H, M in E. exact E.
Qed.
Print Assumptions kid_needed.

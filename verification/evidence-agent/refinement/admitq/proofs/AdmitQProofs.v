(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: proofs of the goals A of GoalsAdmitQ.v about admit_* of gen/.
   A2 goes through the body with any bound k: what a call returned is what the model computes
   at that step. A1 goes through it again and asks of every call only that it ends. A3 and A4
   follow from these two and do not open the body.
   A2 stands first on purpose. The script of A1 also follows the order of the steps, so it too
   fails for a mutant that changes this order, but A1 itself holds of such a mutant; what the
   mutant breaks is A2, and there it must be rejected. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types TextSpec TextAlg GenericAlg ManifestSpec ManifestAlg PolicyAlg
  BoundaryAlg PageAlg W2Types GateA GateASound.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs
  ReprAdmitQ GoalsAdmitQ Loops PolicyProofs BoundaryProofs PageProofs.

(*** What the calls return *)

(* An entry returned with any bound k is the one of `found`, and it is in the manifest. *)
Lemma lookup_found k s m e : manifest_lookup k s.(admit_QuoteItem_ev) m = Ok (Some e) ->
  found s m e /\ In e (entries_of m).
Proof.
  intro H. destruct (L1_holds s.(admit_QuoteItem_ev) m) as [r R]. specialize (R _ (le_n _)).
  destruct L2_holds as [_ First]. pose proof (proj1 (First _ _ _ _ H e) eq_refl) as F.
  unfold found. rewrite R, (proj2 (First _ _ _ _ R e) F). split; [reflexivity|].
  destruct F as (i & I & _). exact (nth_error_In _ _ I).
Qed.

Lemma revoked_any_bound k (l : slice (idris_core_EvId_t * idris_core_Time_t)) ev t b :
  policy_revoked idris_core_EvId_Insts_CoreCmpPartialEqEvId k l ev t = Ok b ->
  b = PolicyAlg.revokedb (absRev absDigest (slice_to_list l)) (absId ev) (num t).
Proof.
  intro H. destruct Pol1_holds as (_ & _ & RevE & _).
  apply (extends_revoked _ l ev t k (k + S (length (slice_to_list l))) ltac:(lia)) in H.
  rewrite RevE in H by lia. injection H as <-. reflexivity.
Qed.

(* An accepted span lies in the text of the entry; Q1 for the call in admit_q. *)
Lemma accepted_span off len e stop :
  span_quote_end off len (alloc_vec_Vec_len e.(manifest_Entry_txt)) = Ok (Some stop) ->
  0 < num len /\ num stop = num off + num len /\ num stop <= vlen e.(manifest_Entry_txt).
Proof.
  intro H. destruct (Q1_holds off len (alloc_vec_Vec_len e.(manifest_Entry_txt)))
    as (r & R & Accepted & Value).
  rewrite H in R. injection R as <-. specialize (Value _ eq_refl).
  destruct (proj1 Accepted (ex_intro _ stop eq_refl)) as [L I].
  change (num (alloc_vec_Vec_len e.(manifest_Entry_txt))) with
    (num (slice_len (text_of e))) in I.
  rewrite num_slice_len in I. change (length (slice_to_list (text_of e))) with
    (vlen e.(manifest_Entry_txt)) in I. lia.
Qed.

Lemma selected sel rev : admit_selected sel rev =
  Ok (ManifestAlg.opt_b (ManifestAlg.id_eqb (absDigest rev : Types.RevId))
    (option_map absDigest sel)).
Proof.
  destruct sel as [x|]; [|reflexivity]. cbn [admit_selected option_map ManifestAlg.opt_b].
  rewrite id_eqb_sym. apply eq_digest.
Qed.

(* The request to the policy that admit_q makes. *)
Definition citation_req (c : admit_RequestContext_t) (e : manifest_Entry_t)
  (t : idris_core_Time_t) : policy_Req_t := {|
  policy_Req_subj := c.(admit_RequestContext_subj);
  policy_Req_obj := e.(manifest_Entry_rev);
  policy_Req_op := Idris_core_Op_Citation;
  policy_Req_ter := c.(admit_RequestContext_ter);
  policy_Req_pur := c.(admit_RequestContext_pur);
  policy_Req_prv := None;
  policy_Req_at := t;
|}.

(* The answer r of page_claim is the page state of the model, with the deadline that the model
   computes from the Anchors of the same request. *)
Definition claim_agrees m pi rq ev preq (start stop : u64)
  (r : option (admit_PageState_t * idris_core_Time_t)) : Prop :=
  let t := num rq.(policy_Req_at) in
  let rev := absDigest rq.(policy_Req_obj) in
  let len := num stop - num start in
  GateA.page_claim (absM m) (absP pi) t rev (num start) len (option_map absPreq preq) =
    option_map (fun p => absPage (fst p)) r /\
  forall page vu, r = Some (page, vu) ->
    num vu = PolicyAlg.leaseQ (absP pi) (absReq rq) (absId ev)
      (GateA.quote_lease_anchors (absM m) (absP pi) t rev (num start) len
        (option_map absPreq preq)).

Lemma page_claim_any_bound k k' m pi rq ev preq (start stop : u64) r : num start < num stop ->
  policy_eval k' pi rq = Ok Policy_PolicyDecision_Allow ->
  admit_page_claim k m pi rq ev preq start stop = Ok r ->
  claim_agrees m pi rq ev preq start stop r.
Proof.
  intros Span Allowed H. unfold claim_agrees. cbv zeta.
  destruct preq as [[fac fallback]|]; unfold admit_page_claim in H; cbv zeta in H;
    cbn [admit_PageRequest_fac admit_PageRequest_fallback] in H;
    apply bind_ok in H; destruct H as (c & C & H);
    cbn [option_map absPreq admit_PageRequest_fac admit_PageRequest_fallback GateA.page_claim
      GateA.quote_lease_anchors W2Types.requested_fac W2Types.fallback].
  - apply bind_ok in H. destruct H as (vu & V & H).
    apply (cover_any_bound _ _ _ _ _ _ _ _ _ Span) in C. destruct C as [Pages Used].
    apply (lease_any_bound _ _ _ _ _ _ _ Allowed) in V.
    change (num vu = PolicyAlg.leaseQ (absP pi) (absReq rq) (absId ev)
      (map absDigest (alloc_vec_Vec_to_list c.(page_Cover_used)))) in V.
    rewrite Used in V. unfold PageAlg.cover in *.
    destruct (PageAlg.choose_pages _ _ _) as [gs|], c.(page_Cover_pages) as [pages|];
      try discriminate Pages.
    + injection H as <-. injection Pages as Pages. split.
      * exact (f_equal2 (fun ps ids => Some (W2Types.Verified (absDigest fac) ps ids))
          (eq_sym Pages) (eq_sym Used)).
      * intros page vu' E. injection E as _ <-. exact V.
    + destruct fallback; injection H as <-; (split; [reflexivity|]); intros page vu' E;
        [injection E as _ <-; exact V|discriminate E].
  - injection H as <-. split; [reflexivity|]. intros page vu E. injection E as _ <-.
    exact (lease_any_bound _ _ _ _ _ _ _ Allowed C).
Qed.

(*** A2. The answer *)

Theorem A2_holds : A2.
Proof.
  intros G inst g p kid m pi c t s k r Graphemes Kid H.
  (* The two sides: outside the exception and inside it. *)
  enough (Side : (absD r = model_answer p m pi c t s /\ ~ beyond_u64 p m pi c t s) \/
    (r = Core_result_Result_Err Admit_QuoteRefusal_BadSpan /\ beyond_u64 p m pi c t s)) by tauto.
  (* A refusal of the model other than unverified_page is never the exception. *)
  assert (Refused : forall w, Ok (Core_result_Result_Err w) = Ok r ->
    model_answer p m pi c t s = W2Types.DW (absW w) ->
    absW w <> W2Types.unverified_page ->
    absD r = model_answer p m pi c t s /\ ~ beyond_u64 p m pi c t s).
  { intros w R Model Other. injection R as <-. split; [symmetry; exact Model|].
    intros [_ [[q D]|D]]; rewrite Model in D; [discriminate D|].
    injection D as D. exact (Other D). }
  (* The answer of the model, computed below along with that of the function. *)
  pose proof (eq_refl (model_answer p m pi c t s)) as Model.
  unfold model_answer at 2, GateA.admitQ in Model.
  unfold admit_admit_q in H. cbv zeta in H.
  (* QS1 *)
  apply bind_ok in H. destruct H as (o & Lookup & H).
  rewrite <- (L3_holds _ _ _ _ Lookup) in Model.
  destruct o as [e|]; cbn [option_map] in Model;
    [|left; exact (Refused _ H Model ltac:(discriminate))].
  apply lookup_found in Lookup. destruct Lookup as [Found _].
  apply bind_ok in H. destruct H as (b & Revoked & H).
  apply revoked_any_bound in Revoked.
  change (b = PolicyAlg.revEb (absP pi) (Types.eid (absE e)) (num t)) in Revoked.
  rewrite <- Revoked in Model.
  destruct b; [left; exact (Refused _ H Model ltac:(discriminate))|].
  (* QS2 *)
  apply bind_ok in H. destruct H as (o & End & H).
  change (alloc_vec_Vec_len e.(manifest_Entry_txt)) with (slice_len (text_of e)) in End.
  pose proof (Q2_gate_holds _ _ _ _ _ (text_length e) End) as Gate.
  destruct (orb _ _) in Model, Gate;
    [rewrite (proj2 Gate eq_refl) in H; left; exact (Refused _ H Model ltac:(discriminate))|].
  destruct o as [stop|]; [|discriminate (proj1 Gate eq_refl)]. clear Gate.
  apply bind_ok in H. destruct H as (o & Slice & H).
  destruct (C1_holds _ _ _ _ End) as [txt Txt].
  change (alloc_vec_Vec_deref e.(manifest_Entry_txt)) with (text_of e) in Slice.
  rewrite Txt in Slice. injection Slice as <-.
  apply accepted_span in End. destruct End as (Len & Stop & Inside).
  (* QS3 *)
  apply bind_ok in H. destruct H as (w & Window & H).
  apply bind_ok in H. destruct H as (b1 & B1 & H).
  apply bind_ok in H. destruct H as (b2 & B2 & H).
  apply (fun I => bstat_any_bound _ _ _ _ _ _ _ _ _ Graphemes Window I) in B1; [|lia].
  apply (fun I => bstat_any_bound _ _ _ _ _ _ _ _ _ Graphemes Window I) in B2; [|lia].
  rewrite <- Stop, <- B1, <- B2 in Model.
  destruct b1, b2; cbn [absBoundary GateA.boundary_failure] in Model;
    try (left; exact (Refused _ H Model ltac:(discriminate))).
  (* QS4 *)
  rewrite selected in H. cbn [bind] in H.
  change (ManifestAlg.opt_b _ _) with (ManifestAlg.opt_b
    (ManifestAlg.id_eqb (Types.erev (absE e))) (W2Types.c_sel (absC c))) in H.
  destruct (ManifestAlg.opt_b _ _); cbn [negb] in Model;
    [|left; exact (Refused _ H Model ltac:(discriminate))].
  (* QS5 *)
  apply bind_ok in H. destruct H as (d & Allowed & H). fold (citation_req c e t) in Allowed, H.
  pose proof (eval_any_bound _ _ _ _ Allowed) as Decision.
  change (GateA.release_req _ _ _ _ _) with (absReq (citation_req c e t)) in Model.
  rewrite <- Decision in Model. cbv zeta in Model.
  destruct d; cbn [absDecision GateA.permission_reason] in Model;
    try (left; exact (Refused _ H Model ltac:(discriminate))).
  (* The model can refuse only for the pages now, so an end beyond u64 is the exception. *)
  assert (Last : (exists q, model_answer p m pi c t s = W2Types.DQ q) \/
    model_answer p m pi c t s = W2Types.DW W2Types.unverified_page).
  { rewrite Model. destruct (GateA.page_claim _ _ _ _ _ _ _); [left; eexists|right]; reflexivity. }
  assert (StopZ : to_Z stop = (to_Z s.(admit_QuoteItem_off) + to_Z s.(admit_QuoteItem_len))%Z)
    by (rewrite <- !num_Z, Stop; apply Nat2Z.inj_add).
  pose proof (to_Z_bounds s.(admit_QuoteItem_len)) as LenZ.
  assert (Exceeds : (u64_max < to_Z e.(manifest_Entry_base) + to_Z stop)%Z ->
    Ok (Core_result_Result_Err Admit_QuoteRefusal_BadSpan) = Ok r ->
    r = Core_result_Result_Err Admit_QuoteRefusal_BadSpan /\ beyond_u64 p m pi c t s).
  { intros X R. injection R as <-. split; [reflexivity|]. split; [|exact Last].
    exists e. split; [exact Found|]. unfold u64_max in X. lia. }
  pose proof (checked_add_spec e.(manifest_Entry_base) s.(admit_QuoteItem_off)) as Start.
  destruct (U64_checked_add _ s.(admit_QuoteItem_off)) as [start|];
    [|right; apply Exceeds; [lia|exact H]].
  pose proof (checked_add_spec e.(manifest_Entry_base) stop) as End.
  destruct (U64_checked_add _ stop) as [stop'|]; [|right; apply Exceeds; [exact End|exact H]].
  left. split.
  2: { intros [(e' & Found' & X) _]. unfold found in Found, Found'. rewrite Found in Found'.
    injection Found' as <-. pose proof (to_Z_bounds stop') as B.
    change (scalar_max U64) with u64_max in B. unfold u64_max in B. lia. }
  (* QS6 and QS7, at the same start and length as in the model. *)
  assert (StartN : num start = num e.(manifest_Entry_base) + num s.(admit_QuoteItem_off))
    by (apply Nat2Z.inj; rewrite Nat2Z.inj_add, !num_Z; exact Start).
  assert (Length : num stop' - num start = num s.(admit_QuoteItem_len)).
  { enough (num stop' = num start + num s.(admit_QuoteItem_len)) by lia.
    apply Nat2Z.inj. rewrite Nat2Z.inj_add, !num_Z. lia. }
  apply bind_ok in H. destruct H as (o & Claim & H).
  apply (fun I => page_claim_any_bound _ _ _ _ _ _ _ _ _ _ I Allowed) in Claim; [|lia].
  destruct Claim as [Page Deadline]. cbv zeta in Page, Deadline.
  rewrite Length, StartN in Page, Deadline.
  change (GateA.page_claim (absM m) (absP pi) (num t) (Types.erev (absE e))
    (Types.base (absE e) + num s.(admit_QuoteItem_off)) (num s.(admit_QuoteItem_len))
    (option_map absPreq s.(admit_QuoteItem_preq)) = option_map (fun p => absPage (fst p)) o) in Page.
  rewrite Page in Model. rewrite Model.
  destruct o as [[page vu]|]; [|injection H as <-; reflexivity].
  specialize (Deadline _ _ eq_refl).
  apply bind_ok in H. destruct H as (text & T & H). injection H as <-.
  destruct (S1_holds (text_of e) s.(admit_QuoteItem_off) s.(admit_QuoteItem_len))
    as (y & Y & _ & Slice).
  rewrite Txt in Y. injection Y as <-. specialize (Slice _ eq_refl).
  assert (Text : absText text = TextAlg.slice (absText e.(manifest_Entry_txt))
    (num s.(admit_QuoteItem_off)) (num s.(admit_QuoteItem_len))).
  { refine (eq_trans _ Slice). apply append_content in T. exact (f_equal (map _) T). }
  unfold absD, absQ. cbn -[TextAlg.slice PolicyAlg.leaseQ GateA.quote_lease_anchors absText].
  rewrite Text, Deadline, StartN, Kid. reflexivity.
Qed.

(*** A1. The function ends *)

(* With n iterations and more, a returns one and the same result. *)
Definition returns {A} n (a : nat -> result A) : Prop :=
  exists r, forall k, n <= k -> a k = Ok r.

Lemma returns_ok {A} n (r : A) : returns n (fun _ => Ok r).
Proof. exists r. reflexivity. Qed.

Lemma returns_bind {A B} n (a : nat -> result A) (f : nat -> A -> result B) : returns n a ->
  (forall x, (forall k, n <= k -> a k = Ok x) -> returns n (fun k => f k x)) ->
  returns n (fun k => bind (a k) (f k)).
Proof.
  intros [x X] F. destruct (F x X) as [r R]. exists r. intros k K. rewrite X by exact K.
  exact (R k K).
Qed.

Lemma page_claim_returns n k' m pi rq ev preq (start stop : u64) : num start < num stop ->
  policy_eval k' pi rq = Ok Policy_PolicyDecision_Allow ->
  2 + cover_size m pi start stop <= n ->
  S (policy_size pi + vlen m.(manifest_Manifest_anchors)) <= n ->
  returns n (fun k => admit_page_claim k m pi rq ev preq start stop).
Proof.
  intros Span Allowed Cover Lease.
  assert (Deadline : forall used, length (slice_to_list used) <= vlen m.(manifest_Manifest_anchors) ->
    returns n (fun k => policy_lease_q k pi rq ev used)).
  { intros used U. destruct (Pol3_holds pi rq ev used (or_introl (ex_intro _ k' Allowed)))
      as (vu & _ & R). exists vu. intros k K. apply R. lia. }
  destruct preq as [preq|]; unfold admit_page_claim; cbv zeta; apply returns_bind.
  - destruct (proj1 Pag_holds m pi rq.(policy_Req_at) rq.(policy_Req_obj)
      preq.(admit_PageRequest_fac) start stop Span) as (c & _ & R).
    exists c. intros k K. apply R. lia.
  - intros c C. specialize (C _ (le_n _)). apply (cover_any_bound _ _ _ _ _ _ _ _ _ Span) in C.
    destruct C as [_ Used]. apply returns_bind.
    + (* The addresses are those of some of the Anchors. *)
      apply Deadline. apply (f_equal (@length _)) in Used. rewrite length_map in Used.
      apply (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ Used)). unfold PageAlg.used.
      rewrite sort_uniq_length, length_map. unfold PageAlg.intersecting.
      rewrite filter_length_le. cbn [absM Types.anchors]. rewrite length_map. reflexivity.
    + intros vu _. destruct c.(page_Cover_pages); [apply returns_ok|].
      destruct preq.(admit_PageRequest_fallback); apply returns_ok.
  - apply Deadline. apply Nat.le_0_l.
  - intros vu _. apply returns_ok.
Qed.

Lemma size_in_sum {A} (f : A -> nat) x l : In x l -> f x <= list_sum (map f l).
Proof.
  intro I. apply in_split in I. destruct I as (l1 & l2 & ->).
  rewrite map_app, list_sum_app. cbn [map]. change (list_sum (f x :: map f l2)) with
    (f x + list_sum (map f l2)). lia.
Qed.

Theorem A1_holds : A1.
Proof.
  intros G inst g p kid m pi c t s Graphemes Fits.
  change (returns (enough_admit m pi) (fun k => admit_admit_q inst k g kid m pi c t s)).
  assert (Enough : 2 + manifest_size m + policy_size pi <= enough_admit m pi) by apply le_n.
  revert Enough. generalize (enough_admit m pi) as n. intros n Enough.
  unfold admit_admit_q. apply returns_bind.
  { destruct (L1_holds s.(admit_QuoteItem_ev) m) as [o R]. exists o. intros k K. apply R.
    unfold enough, manifest_size in *. lia. }
  intros [e|] Lookup; [|apply returns_ok].
  apply (lookup_found n) in Lookup; [|apply le_n]. destruct Lookup as [Found In_m].
  specialize (Fits e Found).
  assert (Entry : S (length (entries_of m)) + entry_size e + 2 * vlen m.(manifest_Manifest_anchors) +
    policy_size pi < n).
  { apply (size_in_sum entry_size) in In_m. unfold manifest_size in Enough. lia. }
  cbv zeta. apply returns_bind.
  { destruct Pol1_holds as (_ & _ & RevE & _). eexists. intros k K. apply RevE.
    change (S (vlen pi.(policy_Policy_rve)) <= k). unfold policy_size in Entry. lia. }
  intros [] _; [apply returns_ok|]. apply returns_bind.
  { destruct (Q1_holds s.(admit_QuoteItem_off) s.(admit_QuoteItem_len)
      (alloc_vec_Vec_len e.(manifest_Entry_txt))) as (o & R & _). exists o. auto. }
  intros [stop|] End; [|apply returns_ok]. specialize (End _ (le_n _)).
  apply accepted_span in End. destruct End as (Len & Stop & Inside). apply returns_bind.
  { destruct (S1_holds (text_of e) s.(admit_QuoteItem_off) s.(admit_QuoteItem_len))
      as (o & R & _). exists o. auto. }
  intros [txt|] Slice; [|apply returns_ok]. specialize (Slice _ (le_n _)).
  assert (Size : vlen e.(manifest_Entry_txt) <= entry_size e) by (unfold entry_size; lia).
  apply returns_bind.
  { destruct (Bnd1_holds e Fits) as (w & _ & _ & _ & R). exists w. intros k K. apply R. lia. }
  intros w Window.
  assert (Status : forall i, num i <= vlen e.(manifest_Entry_txt) ->
    returns n (fun k => boundary_bstat inst k g e w i)).
  { intros i I. destruct (Bnd2_holds G inst g _ e w i Graphemes
      (ex_intro _ n (Window n (le_n _))) I) as (b & _ & R).
    exists b. intros k K. apply R. lia. }
  apply returns_bind; [apply Status; lia|]. intros b1 _.
  apply returns_bind; [apply Status; lia|]. intros b2 _.
  destruct b1, b2; try apply returns_ok.
  apply returns_bind; [rewrite selected; apply returns_ok|].
  intros [] _; [|apply returns_ok]. apply returns_bind.
  { destruct (Pol2_holds pi (citation_req c e t)) as (d & _ & R). exists d. intros k K. apply R. lia. }
  intros [| | |] Allowed; try apply returns_ok. specialize (Allowed _ (le_n _)).
  pose proof (checked_add_num e.(manifest_Entry_base) s.(admit_QuoteItem_off)) as Start.
  destruct (U64_checked_add _ s.(admit_QuoteItem_off)) as [start|]; [|apply returns_ok].
  pose proof (checked_add_num e.(manifest_Entry_base) stop) as End.
  destruct (U64_checked_add _ stop) as [stop'|]; [|apply returns_ok].
  apply returns_bind.
  { apply (page_claim_returns n n); [lia|exact Allowed| |lia].
    unfold cover_size, policy_size in *. lia. }
  intros [[page vu]|] _; [|apply returns_ok].
  apply returns_bind; [|intros text _; apply returns_ok].
  (* The quote is not longer than the text, which is a Vec. *)
  destruct (S2_holds _ _ _ _ Slice) as (Length & _).
  assert (F : fits_usize (slice_to_list txt) = true).
  { pose proof (vec_fits e.(manifest_Entry_txt)) as V. unfold fits_usize in *.
    rewrite Z.leb_le in *. unfold vlen in Inside. lia. }
  set (text := exist _ _ F : alloc_vec_Vec char). exists text. intros k K.
  apply (append_returns (alloc_vec_Vec_new char) txt text eq_refl). lia.
Qed.

(*** A3 and A4. After G2 *)

(* K3 bounds the context on the left by the base, and the end of the window in the revision. *)
Lemma K3_bounds m e : ManifestSpec.K3 (absM m) -> In e (entries_of m) ->
  vlen e.(manifest_Entry_cl) <= num e.(manifest_Entry_base) /\
  (to_Z e.(manifest_Entry_base) + Z.of_nat (vlen e.(manifest_Entry_txt)) +
    Z.of_nat (vlen e.(manifest_Entry_cr)) < 2 ^ 64)%Z.
Proof.
  intros K I. destruct (K (absE e) (in_map absE _ _ I)) as (Left & Right & _).
  cbn [absE Types.cl Types.base] in Left. rewrite absText_length in Left.
  split; [exact Left|]. unfold TextSpec.bounded, TextSpec.bounded_width, ManifestSpec.hi in Right.
  cbn [absE Types.base Types.txt Types.cr] in Right. rewrite !absText_length in Right.
  apply Nat2Z.inj_lt in Right. rewrite Nat2Z.inj_pow, !Nat2Z.inj_add, num_Z in Right. exact Right.
Qed.

Theorem A3_holds : A3.
Proof.
  intros G inst g p kid m pi c t s Graphemes Kid (_ & _ & K & _).
  assert (Fits : forall e, found s m e -> window_fits e).
  { intros e F. apply lookup_found in F. destruct F as [_ I].
    destruct (K3_bounds m e K I) as [Left Right]. unfold window_fits. rewrite R3_holds.
    apply Nat2Z.inj_le in Left. rewrite num_Z in Left. lia. }
  destruct (A1_holds G inst g p kid m pi c t s Graphemes Fits) as [r R]. exists r.
  split; [|exact R].
  apply (A2_holds G inst g p kid m pi c t s _ r Graphemes Kid (R _ (le_n _))).
  (* An answer after QS2 has its span in the text, and the text ends before 2^64. *)
  intros [(e & F & X) Answer]. unfold model_answer, GateA.admitQ in Answer.
  rewrite <- (L3_holds _ _ _ _ F) in Answer. cbn [option_map] in Answer.
  destruct (PolicyAlg.revEb _ _ _); [destruct Answer as [[q D]|D]; discriminate D|].
  destruct (orb _ _) eqn:Span in Answer; [destruct Answer as [[q D]|D]; discriminate D|].
  clear Answer. apply orb_false_iff in Span. destruct Span as [_ Span]. apply Nat.ltb_ge in Span.
  cbn [absE Types.txt] in Span. rewrite absText_length in Span.
  apply lookup_found in F. destruct F as [_ I]. destruct (K3_bounds m e K I) as [_ Right].
  apply Nat2Z.inj_le in Span. rewrite Nat2Z.inj_add, !num_Z in Span. lia.
Qed.

Theorem A4_holds : A4.
Proof.
  intros G inst g p kid m pi c t s k q Graphemes Kid K H.
  destruct (A2_holds G inst g p kid m pi c t s k _ Graphemes Kid H) as [Model Exception].
  apply (GateASound.admitQ_sound _ _ _ _ _ _ _ _ _ _ _ K). symmetry. apply Model.
  intro B. discriminate (Exception B).
Qed.

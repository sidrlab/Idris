(* SPDX-License-Identifier: MPL-2.0 *)
(* Final review of W14, candidate 8d53143d230daa788f1074c3a80efc2ffa9394b1. Built on the
   modules of the candidate, outside the repository:
   1. what A2 and A3 give together: after G2 the exception of A2 is empty and the answer of
      Rust is unique, whatever the bound k;
   2. the goals reach gate_a: at the place of a request SQ the unit of the model holds the image
      of the answer of admit_q, and a quote there satisfies AdmQ;
   3. answers written by hand from A1-r5 Def. 3.2, 4.2, 5.2-5.4 and 10.2, not computed by
      GateA: a window that does not start the revision, a silent oracle with and without att,
      eot, overlapping sources of the deadline, a page dispute with and without fallback.
   rocq c -Q model Idris -R lib IdrisRefinement -R gen IdrisRefinement -R cases IdrisRefinement
     -R w12 IdrisRefinement -R proofs IdrisRefinement <copy of this file> *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Idris Require Types PolicyTypes W2Types ManifestSpec ManifestRefl AdmissibleA GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprAdmitQProofs AdmitQProofs Values.

(*** 1. A2 and A3 together *)

Theorem after_G2_no_exception : forall G (inst : boundary_Graphemes_t G) g p kid m pi c t s,
  graphemes_agree inst g (W2Types.gp_gbw p) -> kid_agrees p kid m ->
  ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
  ~ beyond_u64 p m pi c t s.
Proof.
  intros G inst g p kid m pi c t s Gr K WF B.
  destruct (A3_holds G inst g p kid m pi c t s Gr K WF) as (r & Model & R).
  pose proof (proj2 (A2_holds G inst g p kid m pi c t s _ r Gr K (R _ (le_n _))) B) as E.
  subst r. cbn in Model. destruct B as [_ [[q Q]|W]]; congruence.
Qed.

Theorem after_G2_the_answer_is_unique :
  forall G (inst : boundary_Graphemes_t G) g p kid m pi c t s k k' r r',
  graphemes_agree inst g (W2Types.gp_gbw p) -> kid_agrees p kid m ->
  ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
  admit_admit_q inst k g kid m pi c t s = Ok r ->
  admit_admit_q inst k' g kid m pi c t s = Ok r' -> r = r'.
Proof.
  intros G inst g p kid m pi c t s k k' r r' Gr K WF R R'.
  pose proof (after_G2_no_exception G inst g p kid m pi c t s Gr K WF) as N.
  apply R4_answer_holds.
  rewrite (proj1 (A2_holds G inst g p kid m pi c t s k r Gr K R) N).
  rewrite (proj1 (A2_holds G inst g p kid m pi c t s k' r' Gr K R') N). reflexivity.
Qed.

(*** 2. The object of the theorems is what gate_a releases *)

Theorem gate_a_releases_the_answer_of_admit_q :
  forall G (inst : boundary_Graphemes_t G) g p kid m pi c t history records u sk i s,
  graphemes_agree inst g (W2Types.gp_gbw p) -> kid_agrees p kid m ->
  W2Types.gp_dec_sk p (W2Types.sb u) = Some sk ->
  GateA.preflight p (absM m) (absP pi) (absC c) (num t) sk = None ->
  nth_error (W2Types.sk_items sk) i = Some (absItem s) ->
  exists h items r,
    GateA.gate_a p (W2Types.mkEnv (absM m) (absP pi) history records (absC c) (num t)) u =
      W2Types.UnitOk h items /\
    nth_error items i =
      Some (W2Types.mkItem (absNum s.(admit_QuoteItem_pid)) W2Types.KQ (absD r)) /\
    (forall k, enough_admit m pi <= k -> admit_admit_q inst k g kid m pi c t s = Ok r) /\
    (forall q, r = Core_result_Result_Ok q ->
      AdmissibleA.AdmQ p (absM m) (absP pi) (absC c) (num t) (absItem s) (absQ q)).
Proof.
  intros G inst g p kid m pi c t history records u sk i s Gr K Dec Pre Nth.
  assert (WF : ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m)).
  { apply ManifestRefl.L3_5. unfold GateA.preflight in Pre.
    destruct (ManifestAlg.wf_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m));
      [reflexivity|discriminate Pre]. }
  destruct (A3_holds G inst g p kid m pi c t s Gr K WF) as (r & Model & R).
  unfold GateA.gate_a. cbn [W2Types.env_m W2Types.env_policy W2Types.env_c W2Types.env_t].
  rewrite Dec. cbv zeta. rewrite Pre. do 2 eexists. exists r.
  split; [reflexivity|]. split; [|split; [exact R|]].
  - rewrite !nth_error_map, Nth. cbn [option_map absItem GateA.plan_item GateA.release_item].
    rewrite Model. reflexivity.
  - intros q ->. exact (A4_holds G inst g p kid m pi c t s _ q Gr K (proj1 WF) (R _ (le_n _))).
Qed.

(*** 3. Answers written by hand *)

Abbreviation D n := (digest (repeat 0 30 ++ [n / 256; n mod 256])) (only parsing).
Local Abbreviation ID n := (Types.mkId n) (only parsing).

(* A toy oracle: U+0301 does not separate from what is before it; an edge of the window is
   decided only by its flag. *)
Definition oracle : Types.gbw_type := fun w sot eot j =>
  if Nat.eqb j 0 then (if sot then Some true else None)
  else if Nat.eqb j (length w) then (if eot then Some true else None)
  else match nth_error w j with
       | Some x => Some (negb (Nat.eqb x 769))
       | None => None
       end.
Definition G1 : boundary_Graphemes_t unit := {|
  boundary_Graphemes_t_boundary := fun _ w sot eot j => Ok (oracle (absT w) sot eot (num j)) |}.
Definition p : W2Types.GateParams := W2Types.mkGateParams (Types.mkScheme 32) 9
  oracle (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => ID 7).

(* The revision 10 is `a b e U+0301 f g h`, 7 scalars. *)
Definition entry id base rlen cl txt cr att : manifest_Entry_t := {|
  manifest_Entry_id := id; manifest_Entry_rev := D 10; manifest_Entry_rlen := rlen;
  manifest_Entry_obj := D 20; manifest_Entry_base := base; manifest_Entry_txt := txt;
  manifest_Entry_cl := cl; manifest_Entry_cr := cr; manifest_Entry_att := att;
  manifest_Entry_orig := D 30 |}.
Definition anchor aid off len page fac st : manifest_Anchor_t := {|
  manifest_Anchor_aid := aid; manifest_Anchor_rev := D 10; manifest_Anchor_off := off;
  manifest_Anchor_len := len; manifest_Anchor_fac := fac; manifest_Anchor_page := page;
  manifest_Anchor_label := text []; manifest_Anchor_st := st;
  manifest_Anchor_basis := {| manifest_AnchorBasis_method := 1%u64;
    manifest_AnchorBasis_reviewer := None; manifest_AnchorBasis_prov := D 30 |} |}.
Definition m : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec [
    (* [2, 5) with att at its start, no context on the left, `g` on the right *)
    entry (D 1) 2%u64 (Some 7%u64) (text []) (text [101; 769; 102]) (text [103]) (vec [2%u64]);
    (* the same span, without att *)
    entry (D 2) 2%u64 (Some 7%u64) (text []) (text [101; 769; 102]) (text [103]) (vec []);
    (* [4, 7), the end of the revision, with a left context of two scalars *)
    entry (D 3) 4%u64 (Some 7%u64) (text [101; 769]) (text [102; 103; 104]) (text []) (vec []);
    (* the same, the length of the revision unknown *)
    entry (D 4) 4%u64 None (text [101; 769]) (text [102; 103; 104]) (text []) (vec []) ];
  manifest_Manifest_anchors := vec [
    anchor (D 300) 4%u64 3%u64 6%u64 (D 40) Manifest_AnchorStatus_Verified;
    anchor (D 5) 0%u64 4%u64 5%u64 (D 40) Manifest_AnchorStatus_Verified;
    (* disputes the position 6 *)
    anchor (D 44) 6%u64 1%u64 9%u64 (D 40) Manifest_AnchorStatus_Verified;
    anchor (D 45) 0%u64 7%u64 8%u64 (D 40) Manifest_AnchorStatus_Candidate;
    (* revoked at 50, the moment of the requests *)
    anchor (D 46) 0%u64 7%u64 8%u64 (D 40) Manifest_AnchorStatus_Verified ] |}.

Definition rule eff obj basis from until : policy_Rule_t := {|
  policy_Rule_rid := 1%u64; policy_Rule_eff := eff; policy_Rule_subj := Policy_Pat_Any;
  policy_Rule_obj := obj; policy_Rule_ter := Policy_Pat_Any; policy_Rule_pur := Policy_Pat_Any;
  policy_Rule_op := Idris_core_Op_Citation; policy_Rule_prv := Policy_Pat_Any;
  policy_Rule_basis := basis; policy_Rule_from := from; policy_Rule_until := until |}.
Definition policy rules rvb rve rva : policy_Policy_t := {|
  policy_Policy_pid := D 60; policy_Policy_iss := 1%u64; policy_Policy_delta := 999%u64;
  policy_Policy_rules := rules; policy_Policy_rvb := rvb; policy_Policy_rvo := vec [];
  policy_Policy_rve := rve; policy_Policy_rva := rva; policy_Policy_auth := vec [] |}.
Definition gone : alloc_vec_Vec (idris_core_AnchorId_t * idris_core_Time_t) :=
  vec [(D 46, 50%u64)].
(* One Allow in [0, 90): the deadline is 90. *)
Definition pi0 := policy (vec [rule Policy_Effect_Allow Policy_Pat_Any 1%u64 0%u64 90%u64])
  (vec []) (vec []) gone.
(* Besides it a matching Deny from 80 on, a Deny of another revision, a later revocation of the
   entry 1 at 70 and of the Anchor 5 at 60. *)
Definition pi1 := policy (vec [
    rule Policy_Effect_Deny (Policy_Pat_OneOf (vec [D 11])) 2%u64 0%u64 90%u64;
    rule Policy_Effect_Allow Policy_Pat_Any 1%u64 0%u64 90%u64;
    rule Policy_Effect_Deny Policy_Pat_Any 2%u64 80%u64 95%u64 ])
  (vec []) (vec [(D 1, 70%u64)]) (vec [(D 46, 50%u64); (D 5, 60%u64)]).
(* The only Allow in force stands on a basis revoked at 50, the other one is over at 50. *)
Definition pi2 := policy (vec [
    rule Policy_Effect_Allow Policy_Pat_Any 1%u64 0%u64 90%u64;
    rule Policy_Effect_Allow Policy_Pat_Any 2%u64 0%u64 50%u64 ])
  (vec [(1%u64, 50%u64)]) (vec []) gone.

Definition c : admit_RequestContext_t := {|
  admit_RequestContext_subj := 1%u64; admit_RequestContext_ter := 2%u64;
  admit_RequestContext_pur := 3%u64; admit_RequestContext_loc := 4%u64;
  admit_RequestContext_sel := None |}.
Definition item ev off len preq : admit_QuoteItem_t := {|
  admit_QuoteItem_pid := 8%u64; admit_QuoteItem_ev := ev; admit_QuoteItem_off := off;
  admit_QuoteItem_len := len; admit_QuoteItem_preq := preq |}.
Definition pages fallback : option admit_PageRequest_t := Some {|
  admit_PageRequest_fac := D 40; admit_PageRequest_fallback := fallback |}.

Definition rust pi s : result W2Types.Decision :=
  r <- admit_admit_q G1 (enough_admit m pi) tt (D 7) m pi c 50%u64 s; Ok (absD r).
Definition quote ev off len txt aoff page vu : result W2Types.Decision :=
  Ok (W2Types.DQ (W2Types.mkQuote (ID 8) txt (ID ev) off len (ID 10) (ID 20) (ID 30) aoff (ID 7)
    (ID 60) page vu)).
Definition refused w : result W2Types.Decision := Ok (W2Types.DW w).

(* QS3: att decides where the oracle is silent, and the oracle where it is not. *)
Example att_confirms : rust pi0 (item (D 1) 0%u64 2%u64 None) =
  quote 1 0 2 [101; 769] 2 W2Types.NoClaim 90.
Proof. vm_compute. reflexivity. Qed.
Example without_att_the_boundary_is_unverified :
  rust pi0 (item (D 2) 0%u64 2%u64 None) = refused W2Types.unverified_boundary.
Proof. vm_compute. reflexivity. Qed.
Example a_cut_cluster_is_named_before_an_unverified_boundary :
  rust pi0 (item (D 2) 0%u64 1%u64 None) = refused W2Types.bad_span.
Proof. vm_compute. reflexivity. Qed.
Example the_left_context_and_eot_decide : rust pi0 (item (D 3) 0%u64 3%u64 None) =
  quote 3 0 3 [102; 103; 104] 4 W2Types.NoClaim 90.
Proof. vm_compute. reflexivity. Qed.
Example without_the_length_of_the_revision_the_end_is_unverified :
  rust pi0 (item (D 4) 0%u64 3%u64 None) = refused W2Types.unverified_boundary /\
  rust pi0 (item (D 4) 0%u64 2%u64 None) = quote 4 0 2 [102; 103] 4 W2Types.NoClaim 90.
Proof. vm_compute. split; reflexivity. Qed.

(* QS6: [2, 5) is on the pages 5, 5, 6; the addresses 5 < 300 differ in two bytes. The Anchor 46
   is revoked at 50 itself, 45 is a candidate, 44 is outside of the span. *)
Example pages_in_the_order_of_the_text : rust pi0 (item (D 1) 0%u64 3%u64 (pages false)) =
  quote 1 0 3 [101; 769; 102] 2 (W2Types.Verified (ID 40) [ID 5; ID 6] [ID 5; ID 300]) 90.
Proof. vm_compute. reflexivity. Qed.
(* The position 6 has two pages; the Anchors still count for the deadline. *)
Example a_dispute_without_fallback :
  rust pi0 (item (D 3) 0%u64 3%u64 (pages false)) = refused W2Types.unverified_page.
Proof. vm_compute. reflexivity. Qed.
Example a_dispute_with_fallback : rust pi0 (item (D 3) 0%u64 3%u64 (pages true)) =
  quote 3 0 3 [102; 103; 104] 4 (W2Types.TextOnly (ID 40)) 90.
Proof. vm_compute. reflexivity. Qed.

(* Def. 5.4: 80 is the start of a matching Deny, 70 the revocation of the entry, 60 that of a
   used Anchor. The Deny of another revision does not count at all. *)
Example the_deadline_of_the_text : rust pi1 (item (D 3) 0%u64 3%u64 None) =
  quote 3 0 3 [102; 103; 104] 4 W2Types.NoClaim 80.
Proof. vm_compute. reflexivity. Qed.
Example the_deadline_of_the_entry : rust pi1 (item (D 1) 0%u64 3%u64 None) =
  quote 1 0 3 [101; 769; 102] 2 W2Types.NoClaim 70.
Proof. vm_compute. reflexivity. Qed.
Example the_deadline_of_the_pages : rust pi1 (item (D 1) 0%u64 3%u64 (pages false)) =
  quote 1 0 3 [101; 769; 102] 2 (W2Types.Verified (ID 40) [ID 5; ID 6] [ID 5; ID 300]) 60.
Proof. vm_compute. reflexivity. Qed.
Example a_revoked_basis_and_a_rule_that_is_over :
  rust pi2 (item (D 1) 0%u64 3%u64 None) = refused W2Types.permission_revoked.
Proof. vm_compute. reflexivity. Qed.

(* These data satisfy the premises of the goals: the examples are cases of A3, not of A1 alone. *)
Example the_premises_hold : graphemes_agree G1 tt (W2Types.gp_gbw p) /\ kid_agrees p (D 7) m /\
  ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m).
Proof.
  split; [intros win sot eot j _; reflexivity|]. split; [vm_compute; reflexivity|].
  apply ManifestRefl.L3_5. vm_compute. reflexivity.
Qed.

Print Assumptions after_G2_no_exception.
Print Assumptions after_G2_the_answer_is_unique.
Print Assumptions gate_a_releases_the_answer_of_admit_q.
Print Assumptions the_premises_hold.
Print Assumptions the_deadline_of_the_pages.

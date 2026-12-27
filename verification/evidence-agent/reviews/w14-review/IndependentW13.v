(* SPDX-License-Identifier: MPL-2.0 *)
(* Review of the definitions of W13: checks of ReprAdmitQ.v and GoalsAdmitQ.v that do not use
   the proofs of the candidate. Not a proof of the goals of the stage.
   Run refinement/admitq/build.sh, then in its cache directory (outside the repository):
   rocq c -Q model Idris -R lib IdrisRefinement -R gen IdrisRefinement -R w12 IdrisRefinement
     -R proofs IdrisRefinement <copy of this file outside the repository> *)
From Stdlib Require Import ZArith List Bool Lia Arith Eqdep_dec.
Import ListNotations.
From Idris Require Types ManifestSpec ManifestAlg PolicyTypes PolicyAlg BoundaryAlg PageAlg
  W2Types AdmissibleA GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ.

(*** Building values *)
Notation "'U' n" := (eval_result_refl (mk_scalar U64 n) eq_refl) (at level 9, n at level 9).
Definition zero : u8 := exist _ 0%Z eq_refl.
Definition byte (n : Z) : u8 := match mk_scalar U8 n with Ok x => x | Fail_ _ => zero end.
Definition bytes (n : Z) : list u8 :=
  repeat zero 30 ++ [byte (n / 256)%Z; byte (n mod 256)%Z].
Lemma bytes_len n : (Z.of_nat (length (bytes n)) =? to_Z (32 %usize))%Z = true.
Proof. reflexivity. Qed.
Definition D (n : Z) : idris_core_Digest_t := exist _ (bytes n) (bytes_len n).
Notation "'V' l" := (exist _ l eq_refl) (at level 9, l at level 9).
Notation "'C' n" := (exist (fun z => char_in_S z = true) n%Z eq_refl) (at level 9, n at level 9).

(*** 1. Every field and constructor of the new abs... on pairwise different values *)
Definition rule1 : policy_Rule_t := {|
  policy_Rule_rid := U 1; policy_Rule_eff := Policy_Effect_Deny;
  policy_Rule_subj := Policy_Pat_OneOf (V [U 2; U 3]);
  policy_Rule_obj := Policy_Pat_OneOf (V [D 258]); policy_Rule_ter := Policy_Pat_OneOf (V [U 4]);
  policy_Rule_pur := Policy_Pat_OneOf (V [U 5]); policy_Rule_op := Idris_core_Op_Ocr;
  policy_Rule_prv := Policy_Pat_Any; policy_Rule_basis := U 6;
  policy_Rule_from := U 7; policy_Rule_until := U 8 |}.
Definition auth1 : policy_AuthEntry_t := {|
  policy_AuthEntry_reviewer := U 9; policy_AuthEntry_key := D 10; policy_AuthEntry_proto := D 11;
  policy_AuthEntry_tl := Policy_Pat_OneOf (V []); policy_AuthEntry_from := U 12;
  policy_AuthEntry_until := U 13; policy_AuthEntry_revoked := Some (U 14) |}.
Definition policy1 : policy_Policy_t := {|
  policy_Policy_pid := D 15; policy_Policy_iss := U 16; policy_Policy_delta := U 17;
  policy_Policy_rules := V [rule1]; policy_Policy_rvb := V [(U 18, U 19)];
  policy_Policy_rvo := V [(D 20, U 21)]; policy_Policy_rve := V [(D 22, U 23)];
  policy_Policy_rva := V [(D 24, U 25)]; policy_Policy_auth := V [auth1] |}.
Example fields_policy : absP policy1 = PolicyTypes.mkPolicy (Types.mkId 15) 16 17
  [PolicyTypes.mkRule (Types.mkId 1) PolicyTypes.DenyRule
    (PolicyTypes.OneOf [Types.mkId 2; Types.mkId 3]) (PolicyTypes.OneOf [Types.mkId 258])
    (PolicyTypes.OneOf [Types.mkId 4]) (PolicyTypes.OneOf [Types.mkId 5]) PolicyTypes.ocr
    PolicyTypes.Any (Types.mkId 6) 7 8]
  [(Types.mkId 18, 19)] [(Types.mkId 20, 21)] [(Types.mkId 22, 23)] [(Types.mkId 24, 25)]
  [PolicyTypes.mkAuthEntry (Types.mkId 9) (Types.mkId 10) (Types.mkId 11) (PolicyTypes.OneOf [])
    12 13 (Some 14)].
Proof. vm_compute. reflexivity. Qed.
Example fields_context : absC {| admit_RequestContext_subj := U 1; admit_RequestContext_ter := U 2;
    admit_RequestContext_pur := U 3; admit_RequestContext_loc := U 4;
    admit_RequestContext_sel := Some (D 5) |} =
  W2Types.mkContext (Types.mkId 1) (Types.mkId 2) (Types.mkId 3) (Types.mkId 4)
    (Some (Types.mkId 5)).
Proof. vm_compute. reflexivity. Qed.
Example fields_item : absItem {| admit_QuoteItem_pid := U 1; admit_QuoteItem_ev := D 2;
    admit_QuoteItem_off := U 3; admit_QuoteItem_len := U 4;
    admit_QuoteItem_preq := Some {| admit_PageRequest_fac := D 5; admit_PageRequest_fallback := true |} |} =
  W2Types.SQ (Types.mkId 1) (Types.mkId 2) 3 4 (Some (W2Types.mkPageRequest (Types.mkId 5) true)).
Proof. vm_compute. reflexivity. Qed.
Example fields_quote : absD (Core_result_Result_Ok {|
    admit_QuoteOut_pid := U 1; admit_QuoteOut_txt := V [C 65; C 66]; admit_QuoteOut_ev := D 2;
    admit_QuoteOut_off := U 3; admit_QuoteOut_len := U 4; admit_QuoteOut_rev := D 5;
    admit_QuoteOut_obj := D 6; admit_QuoteOut_orig := D 7; admit_QuoteOut_aoff := U 8;
    admit_QuoteOut_kid := D 9; admit_QuoteOut_ppid := D 10;
    admit_QuoteOut_page := Admit_PageState_Verified (D 11) (V [U 13; U 12]) (V [D 15; D 14]);
    admit_QuoteOut_vu := U 16 |}) =
  W2Types.DQ (W2Types.mkQuote (Types.mkId 1) [65; 66] (Types.mkId 2) 3 4 (Types.mkId 5)
    (Types.mkId 6) (Types.mkId 7) 8 (Types.mkId 9) (Types.mkId 10)
    (W2Types.Verified (Types.mkId 11) [Types.mkId 13; Types.mkId 12] [Types.mkId 15; Types.mkId 14]) 16).
Proof. vm_compute. reflexivity. Qed.

(*** 2. What no goal sees: with iss and ttl exchanged the gate of the model answers the same *)
Definition swap (pi : PolicyTypes.Policy) : PolicyTypes.Policy :=
  PolicyTypes.mkPolicy (PolicyTypes.policy_id pi) (PolicyTypes.ttl pi) (PolicyTypes.iss pi)
    (PolicyTypes.rules pi) (PolicyTypes.rvb pi) (PolicyTypes.rvo pi) (PolicyTypes.rve pi)
    (PolicyTypes.rva pi) (PolicyTypes.auth pi).
Lemma swap_leaseQ pi rq ev l : PolicyAlg.leaseQ (swap pi) rq ev l = PolicyAlg.leaseQ pi rq ev l.
Proof.
  unfold PolicyAlg.leaseQ, PolicyAlg.lease. cbn [swap PolicyTypes.iss PolicyTypes.ttl].
  rewrite (Nat.add_comm (PolicyTypes.ttl pi)). reflexivity.
Qed.
Lemma swap_admitQ p m pi c t id ev off len preq :
  GateA.admitQ p m (swap pi) c t id ev off len preq = GateA.admitQ p m pi c t id ev off len preq.
Proof.
  unfold GateA.admitQ. destruct (ManifestAlg.lookup ev m) as [e|]; [|reflexivity].
  cbv zeta. rewrite swap_leaseQ. reflexivity.
Qed.
Lemma swap_injective pi pi' : swap pi = swap pi' -> pi = pi'.
Proof. destruct pi, pi'. unfold swap; simpl. intro H; injection H; intros; subst; reflexivity. Qed.

(*** 3. The goals that need no loop: provable as they are stated *)
Lemma scalar_inj ty (x y : scalar ty) : num x = num y -> x = y.
Proof.
  destruct x as [x Hx], y as [y Hy]; unfold num, to_Z; simpl; intro H.
  assert (x = y).
  { unfold scalar_in_bounds in Hx, Hy. apply andb_true_iff in Hx, Hy.
    destruct Hx as [Hx _], Hy as [Hy _]. apply Z.leb_le in Hx, Hy. lia. }
  subst y. f_equal. apply UIP_dec. apply bool_dec.
Qed.
Lemma check_R4_refusal : R4_refusal.
Proof. intros [] []; simpl; intro H; try reflexivity; discriminate H. Qed.
Lemma check_R5_op : R5_op.
Proof.
  intros o o'; destruct o, o'; do 2 eexists; (split; [reflexivity|split; [reflexivity|]]);
    vm_compute; split; intro H; try reflexivity; discriminate H.
Qed.

(* The premise about Graphemes holds for some instance, whatever gbw is. *)
Lemma graphemes_satisfiable gbw : exists G (inst : boundary_Graphemes_t G) g,
  graphemes_agree inst g gbw.
Proof.
  exists unit, {| boundary_Graphemes_t_boundary :=
    fun _ win sot eot j => Ok (gbw (absT win) sot eot (num j)) |}, tt.
  intros win sot eot j _. reflexivity.
Qed.

(*** 4. Edges of u64. base and the policy are variables for the model, so nat is not expanded *)
Definition yes : boundary_Graphemes_t unit :=
  {| boundary_Graphemes_t_boundary := fun _ _ _ _ _ => Ok (Some true) |}.
Definition entry (id : Z) (base : u64) : manifest_Entry_t := {|
  manifest_Entry_id := D id; manifest_Entry_rev := D 10; manifest_Entry_rlen := None;
  manifest_Entry_obj := D 20; manifest_Entry_base := base;
  manifest_Entry_txt := V [C 65; C 66; C 67; C 68]; manifest_Entry_cl := V [];
  manifest_Entry_cr := V []; manifest_Entry_att := V []; manifest_Entry_orig := D 30 |}.
Definition man (es : list manifest_Entry_t) (Hes : fits_usize es = true)
  (l : list manifest_Anchor_t) (Hl : fits_usize l = true) : manifest_Manifest_t := {|
  manifest_Manifest_schema := U 1; manifest_Manifest_entries := exist _ es Hes;
  manifest_Manifest_anchors := exist _ l Hl |}.
Definition allow (until : u64) : policy_Rule_t := {|
  policy_Rule_rid := U 1; policy_Rule_eff := Policy_Effect_Allow; policy_Rule_subj := Policy_Pat_Any;
  policy_Rule_obj := Policy_Pat_Any; policy_Rule_ter := Policy_Pat_Any;
  policy_Rule_pur := Policy_Pat_Any; policy_Rule_op := Idris_core_Op_Citation;
  policy_Rule_prv := Policy_Pat_Any; policy_Rule_basis := U 1; policy_Rule_from := U 0;
  policy_Rule_until := until |}.
Definition pol (iss delta : u64) (l : list policy_Rule_t) (Hl : fits_usize l = true) : policy_Policy_t := {|
  policy_Policy_pid := D 3; policy_Policy_iss := iss; policy_Policy_delta := delta;
  policy_Policy_rules := exist _ l Hl; policy_Policy_rvb := V []; policy_Policy_rvo := V [];
  policy_Policy_rve := V []; policy_Policy_rva := V []; policy_Policy_auth := V [] |}.
Definition ctx : admit_RequestContext_t := {|
  admit_RequestContext_subj := U 4; admit_RequestContext_ter := U 5; admit_RequestContext_pur := U 6;
  admit_RequestContext_loc := U 7; admit_RequestContext_sel := Some (D 10) |}.
Definition item (preq : option admit_PageRequest_t) : admit_QuoteItem_t := {|
  admit_QuoteItem_pid := U 8; admit_QuoteItem_ev := D 1; admit_QuoteItem_off := U 1;
  admit_QuoteItem_len := U 3; admit_QuoteItem_preq := preq |}.
Definition par : W2Types.GateParams := W2Types.mkGateParams (Types.mkScheme 32) 100
  (fun _ _ _ _ => Some true) (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => Types.mkId 2).
Definition M base := man [entry 1 base] eq_refl [] eq_refl.
Definition P := pol (U 0) (U 1000) [allow (U 900)] eq_refl.
Definition ask := Some {| admit_PageRequest_fac := D 40; admit_PageRequest_fallback := false |}.

Lemma yes_agrees : graphemes_agree yes tt (W2Types.gp_gbw par).
Proof. intros win sot eot j _. reflexivity. Qed.
Lemma kid_ok base : kid_agrees par (D 2) (M base).
Proof. vm_compute. reflexivity. Qed.
Lemma model_quote base : exists q, model_answer par (M base) P ctx (U 50) (item None) = W2Types.DQ q.
Proof. eexists. vm_compute. reflexivity. Qed.
Lemma model_page base : model_answer par (M base) P ctx (U 50) (item ask) = W2Types.DW W2Types.unverified_page.
Proof. vm_compute. reflexivity. Qed.
Lemma found_it base : found (item None) (M base) (entry 1 base) /\ found (item ask) (M base) (entry 1 base).
Proof. split; vm_compute; reflexivity. Qed.

(* 2^64 - 4 is the first base with base + 1 + 3 = 2^64: the exception, for a quote and for pages. *)
Definition edge : u64 := U 18446744073709551612.
Example exception_quote : beyond_u64 par (M edge) P ctx (U 50) (item None).
Proof.
  split; [exists (entry 1 edge); split; [exact (proj1 (found_it edge))|vm_compute; discriminate]|].
  left. exact (model_quote edge).
Qed.
Example exception_page : beyond_u64 par (M edge) P ctx (U 50) (item ask).
Proof.
  split; [exists (entry 1 edge); split; [exact (proj2 (found_it edge))|vm_compute; discriminate]|].
  right. exact (model_page edge).
Qed.
Definition rust base pi preq k := admit_admit_q yes k tt (D 2) (M base) pi ctx (U 50) (item preq).
Definition k0 pi : nat := 2 + (1 + 4) + policy_size pi.
Example k0_is : k0 P = enough_admit (M edge) P. Proof. reflexivity. Qed.
Example rust_quote : rust edge P None (k0 P) = Ok (Core_result_Result_Err Admit_QuoteRefusal_BadSpan).
Proof. vm_compute. reflexivity. Qed.
Example rust_page : rust edge P ask (k0 P) = Ok (Core_result_Result_Err Admit_QuoteRefusal_BadSpan).
Proof. vm_compute. reflexivity. Qed.
(* One less: base + off + len = 2^64 - 1, a quote again, so the bound 2^64 of beyond_u64 is exact. *)
Example rust_last : exists q, rust (U 18446744073709551611) P None (k0 P) = Ok (Core_result_Result_Ok q).
Proof. eexists. vm_compute. reflexivity. Qed.

(* Pol3: without either premise the goal is false, so the premise is not superfluous. *)
Definition late : policy_Policy_t := pol (U 1) (U 18446744073709551615) [] eq_refl.
Definition req : policy_Req_t := {| policy_Req_subj := U 4; policy_Req_obj := D 10;
  policy_Req_op := Idris_core_Op_Citation; policy_Req_ter := U 5; policy_Req_pur := U 6;
  policy_Req_prv := None; policy_Req_at := U 50 |}.
Definition nothing : slice idris_core_AnchorId_t := V [].
Lemma late_model iss delta : PolicyAlg.leaseQ (absP (pol iss delta [] eq_refl)) (absReq req)
  (absId (D 1)) (map absDigest (slice_to_list nothing)) = num iss + num delta.
Proof. reflexivity. Qed.
Lemma num_Z ty (x : scalar ty) : Z.of_nat (num x) = to_Z x.
Proof.
  destruct x as [x Hx]; unfold num, to_Z; simpl. apply Z2Nat.id.
  unfold scalar_in_bounds in Hx. apply andb_true_iff in Hx. apply Z.leb_le. exact (proj1 Hx).
Qed.
Lemma late_sum (vu iss delta : u64) : num vu = num iss + num delta ->
  to_Z vu = (to_Z iss + to_Z delta)%Z.
Proof. intro H. rewrite <- !num_Z, H. apply Nat2Z.inj_add. Qed.
Definition value (x : result idris_core_Time_t) : Z := match x with Ok v => to_Z v | _ => (-1)%Z end.
Lemma late_rust : value (policy_lease_q 5 late req (D 1) nothing) = 18446744073709551615%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma late_input : (to_Z (policy_Policy_iss late) + to_Z (policy_Policy_delta late))%Z = 18446744073709551616%Z.
Proof. vm_compute. reflexivity. Qed.
Example Pol3_premise : ~ exists vu, num vu = PolicyAlg.leaseQ (absP late) (absReq req) (absId (D 1))
    (map absDigest (slice_to_list nothing)) /\
  forall k, S (policy_size late + length (slice_to_list nothing)) <= k ->
    policy_lease_q k late req (D 1) nothing = Ok vu.
Proof.
  intros [vu [H F]].
  pose proof (eq_trans H (late_model (policy_Policy_iss late) (policy_Policy_delta late))) as H'.
  apply late_sum in H'. rewrite late_input in H'.
  specialize (F 5 ltac:(vm_compute; lia)).
  pose proof late_rust as E. rewrite F in E. unfold value in E. rewrite H' in E. discriminate E.
Qed.

(*** 5. The stated bounds k on inputs that need the most iterations, and the answers there *)
Definition piece (n : Z) (off len page : u64) (st : manifest_AnchorStatus_t) (rev : Z) : manifest_Anchor_t := {|
  manifest_Anchor_aid := D n; manifest_Anchor_rev := D rev; manifest_Anchor_off := off;
  manifest_Anchor_len := len; manifest_Anchor_fac := D 40; manifest_Anchor_page := page;
  manifest_Anchor_label := V []; manifest_Anchor_st := st;
  manifest_Anchor_basis := {| manifest_AnchorBasis_method := U 1;
    manifest_AnchorBasis_reviewer := None; manifest_AnchorBasis_prov := D 30 |} |}.
Definition ver := Manifest_AnchorStatus_Verified.
Definition cand := Manifest_AnchorStatus_Candidate.
Definition anchor_lists : list { l : list manifest_Anchor_t | fits_usize l = true } := [
  V []; V [piece 9 (U 100) (U 4) (U 1) ver 10];
  V [piece 9 (U 100) (U 4) (U 1) ver 10; piece 8 (U 100) (U 4) (U 1) ver 10; piece 7 (U 0) (U 200) (U 1) ver 10];
  V [piece 9 (U 100) (U 4) (U 1) ver 10; piece 9 (U 100) (U 4) (U 1) ver 10];
  V [piece 9 (U 100) (U 4) (U 1) ver 10; piece 8 (U 102) (U 1) (U 2) ver 10];
  V [piece 9 (U 100) (U 2) (U 1) ver 10; piece 300 (U 102) (U 1) (U 2) ver 10; piece 1 (U 103) (U 9) (U 1) ver 10];
  V [piece 9 (U 100) (U 2) (U 1) ver 10; piece 8 (U 103) (U 1) (U 2) ver 10];
  V [piece 9 (U 100) (U 4) (U 1) cand 10; piece 8 (U 100) (U 4) (U 2) ver 11; piece 7 (U 104) (U 4) (U 3) ver 10];
  V [piece 9 (U 100) (U 4) (U 1) ver 10; piece 8 (U 101) (U 0) (U 2) ver 10; piece 6 (U 96) (U 4) (U 5) ver 10] ].
Definition reva (l : list (idris_core_AnchorId_t * idris_core_Time_t)) (H : fits_usize l = true)
  (rs : list policy_Rule_t) (Hr : fits_usize rs = true) : policy_Policy_t := {|
  policy_Policy_pid := D 3; policy_Policy_iss := U 0; policy_Policy_delta := U 1000;
  policy_Policy_rules := exist _ rs Hr; policy_Policy_rvb := V [(U 2, U 50); (U 1, U 70)];
  policy_Policy_rvo := V [(D 11, U 1); (D 10, U 80)]; policy_Policy_rve := V [(D 1, U 51); (D 5, U 10)];
  policy_Policy_rva := exist _ l H; policy_Policy_auth := V [] |}.
Definition other (eff : policy_Effect_t) (basis from until : u64) (s : policy_Pat_t idris_core_SubjId_t) : policy_Rule_t := {|
  policy_Rule_rid := U 2; policy_Rule_eff := eff; policy_Rule_subj := s; policy_Rule_obj := Policy_Pat_Any;
  policy_Rule_ter := Policy_Pat_Any; policy_Rule_pur := Policy_Pat_Any; policy_Rule_op := Idris_core_Op_Citation;
  policy_Rule_prv := Policy_Pat_Any; policy_Rule_basis := basis; policy_Rule_from := from; policy_Rule_until := until |}.
Definition subj4 : policy_Pat_t idris_core_SubjId_t := Policy_Pat_OneOf (V [U 3; U 5; U 4]).
Definition gone : policy_Policy_t := {| policy_Policy_pid := D 3; policy_Policy_iss := U 0;
  policy_Policy_delta := U 1000; policy_Policy_rules := V [allow (U 60)]; policy_Policy_rvb := V [];
  policy_Policy_rvo := V []; policy_Policy_rve := V [(D 1, U 50)]; policy_Policy_rva := V [];
  policy_Policy_auth := V [] |}.
Definition policies : list policy_Policy_t := [
  P; gone; reva [] eq_refl [allow (U 60)] eq_refl; reva [(D 9, U 50); (D 8, U 51)] eq_refl [allow (U 60)] eq_refl;
  reva [(D 9, U 51)] eq_refl [allow (U 60); other Policy_Effect_Deny (U 1) (U 50) (U 51) subj4] eq_refl;
  reva [] eq_refl [allow (U 60); other Policy_Effect_Deny (U 1) (U 51) (U 52) subj4] eq_refl;
  reva [] eq_refl [other Policy_Effect_Allow (U 2) (U 0) (U 60) subj4] eq_refl;
  reva [] eq_refl [other Policy_Effect_Allow (U 3) (U 0) (U 50) subj4] eq_refl ].
(* Also a position without an answer of the oracle and one with No. *)
Definition gbw3 (a b : nat) : Types.gbw_type := fun _ sot _ j =>
  if j =? a then None else if j =? b then Some false else Some true.
Definition inst3 a b : boundary_Graphemes_t unit := {| boundary_Graphemes_t_boundary :=
  fun _ win sot eot j => Ok (gbw3 a b (absT win) sot eot (num j)) |}.
Definition ctxs := [ctx; {| admit_RequestContext_subj := U 4; admit_RequestContext_ter := U 5;
  admit_RequestContext_pur := U 6; admit_RequestContext_loc := U 7; admit_RequestContext_sel := None |};
  {| admit_RequestContext_subj := U 4; admit_RequestContext_ter := U 5;
  admit_RequestContext_pur := U 6; admit_RequestContext_loc := U 7; admit_RequestContext_sel := Some (D 11) |}].
Definition u (n : nat) : u64 := match mk_scalar U64 (Z.of_nat n) with Ok x => x | _ => U 0 end.
Definition items := flat_map (fun ev => flat_map (fun o => flat_map (fun l => map (fun q =>
  {| admit_QuoteItem_pid := U 8; admit_QuoteItem_ev := D ev; admit_QuoteItem_off := u o;
     admit_QuoteItem_len := u l; admit_QuoteItem_preq := q |})
  [None; ask; Some {| admit_PageRequest_fac := D 40; admit_PageRequest_fallback := true |}])
  [0; 1; 2; 4; 5]) [0; 1; 4]) [1%Z; 9%Z].

Definition par3 a b := W2Types.mkGateParams (Types.mkScheme 32) 100 (gbw3 a b)
  (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => Types.mkId 2).
Definition dec_eq : forall x y : W2Types.Decision, {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.
Definition agrees k (x : result _) (d : W2Types.Decision) : bool := (0 <=? k) &&
  match x with Ok r => if dec_eq (absD r) d then true else false | Fail_ _ => false end.
Definition manifest (a : { l : list manifest_Anchor_t | fits_usize l = true }) :=
  man [entry 1 (U 100)] eq_refl (proj1_sig a) (proj2_sig a).
Definition case (ab : nat * nat) c pi a s : bool :=
  let m := manifest a in let k := enough_admit m pi in
  agrees k (admit_admit_q (inst3 (fst ab) (snd ab)) k tt (D 2) m pi c (U 50) s)
    (model_answer (par3 (fst ab) (snd ab)) m pi c (U 50) s).
Definition cases : list bool :=
  flat_map (fun ab => flat_map (fun c => flat_map (fun pi => flat_map (fun a =>
    map (case ab c pi a) items) anchor_lists) policies) ctxs) [(99, 99); (0, 99); (4, 1); (99, 4)].
Example number_of_cases : N.of_nat (length cases) = 77760%N. Proof. vm_compute. reflexivity. Qed.
Example all_agree : forallb id cases = true. Proof. vm_compute. reflexivity. Qed.
(* The answers of the model on these cases, by kind: quotes without pages, with pages, marked
   text only; then every reason that admitQ can give. None is absent. *)
Definition kind (d : W2Types.Decision) : nat :=
  match d with
  | W2Types.DQ q => match W2Types.q_page q with
      | W2Types.NoClaim => 0 | W2Types.Verified _ _ _ => 1 | W2Types.TextOnly _ => 2 end
  | W2Types.DW W2Types.missing_entry => 3 | W2Types.DW W2Types.evidence_revoked => 4
  | W2Types.DW W2Types.bad_span => 5 | W2Types.DW W2Types.unverified_boundary => 6
  | W2Types.DW W2Types.context_mismatch => 7 | W2Types.DW W2Types.permission_revoked => 8
  | W2Types.DW W2Types.permission_denied => 9 | W2Types.DW W2Types.permission_unknown => 10
  | W2Types.DW W2Types.unverified_page => 11 | _ => 12 end.
Definition kinds : list nat := flat_map (fun ab => flat_map (fun c => flat_map (fun pi => flat_map (fun a =>
  map (fun s => kind (model_answer (par3 (fst ab) (snd ab)) (manifest a) pi c (U 50) s)) items)
  anchor_lists) policies) ctxs) [(99, 99); (0, 99); (4, 1); (99, 4)].
Eval vm_compute in map (fun n => N.of_nat (count_occ Nat.eq_dec kinds n)) (seq 0 13).

(* Pag1, Pag2 at the stated bound for every span of the text. *)
Definition ids {tag} (l : list (Types.Id tag)) := map Types.id_nat l.
Definition same (l l' : list nat) := if list_eq_dec Nat.eq_dec l l' then true else false.
Definition pag pi a st en : bool :=
  let m := manifest a in
  match page_cover (2 + cover_size m pi (u st) (u en)) m pi (U 50) (D 10) (D 40) (u st) (u en) with
  | Ok c =>
      match c.(page_Cover_pages), PageAlg.cover (absM m) (absP pi) 50 (Types.mkId 10) (Types.mkId 40) st (en - st) with
      | Some v, Some (ps, _) => same (map num (alloc_vec_Vec_to_list v)) (ids ps)
      | None, None => true | _, _ => false end &&
      same (map digest_num (alloc_vec_Vec_to_list c.(page_Cover_used)))
        (ids (PageAlg.used (absM m) (absP pi) 50 (Types.mkId 10) (Types.mkId 40) st (en - st)))
  | Fail_ _ => false end.
Example pages_agree : forallb (fun pi => forallb (fun a => forallb (fun s =>
  forallb (fun n => pag pi a s (s + n)) [1; 2; 3; 4; 5]) [98; 99; 100; 101; 102; 103; 104])
  anchor_lists) policies = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions swap_admitQ.
Print Assumptions check_R5_op.
Print Assumptions exception_quote.
Print Assumptions exception_page.
Print Assumptions Pol3_premise.
Print Assumptions all_agree.
Print Assumptions pages_agree.

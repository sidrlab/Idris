(* SPDX-License-Identifier: MPL-2.0 *)
(* W14: admit_q of gen/ computed and compared with GateA.admitQ.
   admit_q_examples and admit_q are the files of crates/evidence-core/tests/model of the slice,
   which ../build.sh takes from its commit: the examples of the contract and 216 spans of a
   small manifest. Their data are values of the model; the values of Rust are built from them
   by functions, and that the image of what is built is the data is computed too.
   The bound k is everywhere the one of A1, enough_admit. *)
From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import (notations) String.
Import ListNotations.
From Idris Require Import Types PolicyTypes W2Types.
From Idris Require ManifestSpec ManifestRefl GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ Loops Values.
Require admit_q admit_q_examples.

(*** From the model to Rust. What the cases do not need is a failure, not a default *)

Definition rust_u64 (n : nat) : result u64 := mk_scalar U64 (Z.of_nat n).
Definition rust_num {tag} (i : Id tag) : result u64 := rust_u64 (id_nat i).
(* Two bytes suffice: a number from 2^16 on fails. *)
Definition rust_digest {tag} (i : Id tag) : result idris_core_Digest_t :=
  let z := Z.of_nat (id_nat i) in mk_digest (repeat 0 30 ++ [z / 256; z mod 256])%Z.
Definition rust_text (x : Text) : result (alloc_vec_Vec char) := mk_text (map Z.of_nat x).
Definition rust_vec {A T} (f : A -> result T) (l : list A) : result (alloc_vec_Vec T) :=
  l <- map_ok f l; mk_vec l.
Definition rust_option {A T} (f : A -> result T) (o : option A) : result (option T) :=
  match o with Some x => y <- f x; Ok (Some y) | None => Ok None end.

Definition rust_entry (e : Entry) : result manifest_Entry_t :=
  id <- rust_digest (eid e); rev <- rust_digest (erev e); rlen <- rust_option rust_u64 (rlen e);
  obj <- rust_digest (eobj e); base <- rust_u64 (base e); txt <- rust_text (txt e);
  cl <- rust_text (cl e); cr <- rust_text (cr e); att <- rust_vec rust_u64 (att e);
  orig <- rust_digest (orig e);
  Ok {|
    manifest_Entry_id := id;
    manifest_Entry_rev := rev;
    manifest_Entry_rlen := rlen;
    manifest_Entry_obj := obj;
    manifest_Entry_base := base;
    manifest_Entry_txt := txt;
    manifest_Entry_cl := cl;
    manifest_Entry_cr := cr;
    manifest_Entry_att := att;
    manifest_Entry_orig := orig;
  |}.
Definition rust_status (s : AnchorStatus) : manifest_AnchorStatus_t :=
  match s with
  | verified => Manifest_AnchorStatus_Verified
  | candidate => Manifest_AnchorStatus_Candidate
  | unavailable => Manifest_AnchorStatus_Unavailable
  end.
Definition rust_anchor (a : Anchor) : result manifest_Anchor_t :=
  id <- rust_digest (aid a); rev <- rust_digest (arev a); off <- rust_u64 (aoff a);
  len <- rust_u64 (alen a); fac <- rust_digest (fac a); page <- rust_num (page a);
  label <- rust_text (label a); method <- rust_u64 (method (basis a));
  reviewer <- rust_option rust_num (reviewer (basis a)); prov <- rust_digest (prov (basis a));
  Ok {|
    manifest_Anchor_aid := id;
    manifest_Anchor_rev := rev;
    manifest_Anchor_off := off;
    manifest_Anchor_len := len;
    manifest_Anchor_fac := fac;
    manifest_Anchor_page := page;
    manifest_Anchor_label := label;
    manifest_Anchor_st := rust_status (ast a);
    manifest_Anchor_basis := {|
      manifest_AnchorBasis_method := method;
      manifest_AnchorBasis_reviewer := reviewer;
      manifest_AnchorBasis_prov := prov;
    |};
  |}.
Definition rust_manifest (m : Manifest) : result manifest_Manifest_t :=
  schema <- rust_u64 (schema m); entries <- rust_vec rust_entry (entries m);
  anchors <- rust_vec rust_anchor (anchors m);
  Ok {|
    manifest_Manifest_schema := schema;
    manifest_Manifest_entries := entries;
    manifest_Manifest_anchors := anchors;
  |}.

Definition rust_pat {A T} (f : A -> result T) (p : Pat A) : result (policy_Pat_t T) :=
  match p with Any => Ok Policy_Pat_Any | OneOf l => l <- rust_vec f l; Ok (Policy_Pat_OneOf l) end.
Definition rust_effect (e : Effect) : policy_Effect_t :=
  match e with AllowRule => Policy_Effect_Allow | DenyRule => Policy_Effect_Deny end.
Definition rust_op (o : Op) : result idris_core_Op_t :=
  match o with citation => Ok Idris_core_Op_Citation | _ => Fail_ Failure end.
Definition rust_rule (r : Rule) : result policy_Rule_t :=
  id <- rust_num (rid r); subj <- rust_pat rust_num (rule_subj r);
  obj <- rust_pat rust_digest (rule_obj r); ter <- rust_pat rust_num (rule_ter r);
  pur <- rust_pat rust_num (rule_pur r); op <- rust_op (rule_op r);
  prv <- rust_pat rust_num (rule_prv r); basis <- rust_num (rule_basis r);
  from <- rust_u64 (rule_from r); until <- rust_u64 (rule_until r);
  Ok {|
    policy_Rule_rid := id;
    policy_Rule_eff := rust_effect (eff r);
    policy_Rule_subj := subj;
    policy_Rule_obj := obj;
    policy_Rule_ter := ter;
    policy_Rule_pur := pur;
    policy_Rule_op := op;
    policy_Rule_prv := prv;
    policy_Rule_basis := basis;
    policy_Rule_from := from;
    policy_Rule_until := until;
  |}.
Definition rust_revocations {A T} (f : A -> result T) (l : list (A * Time)) :
  result (alloc_vec_Vec (T * idris_core_Time_t)) :=
  rust_vec (fun r => x <- f (fst r); t <- rust_u64 (snd r); Ok (x, t)) l.
Definition rust_policy (p : Policy) : result policy_Policy_t :=
  id <- rust_digest (policy_id p); from <- rust_u64 (iss p); delta <- rust_u64 (ttl p);
  rules <- rust_vec rust_rule (rules p); rvb <- rust_revocations rust_num (rvb p);
  rvo <- rust_revocations rust_digest (rvo p); rve <- rust_revocations rust_digest (rve p);
  rva <- rust_revocations rust_digest (rva p);
  auth <- rust_vec (fun _ => Fail_ Failure) (auth p);
  Ok {|
    policy_Policy_pid := id;
    policy_Policy_iss := from;
    policy_Policy_delta := delta;
    policy_Policy_rules := rules;
    policy_Policy_rvb := rvb;
    policy_Policy_rvo := rvo;
    policy_Policy_rve := rve;
    policy_Policy_rva := rva;
    policy_Policy_auth := auth;
  |}.

Definition rust_context (c : RequestContext) : result admit_RequestContext_t :=
  subj <- rust_num (c_subj c); ter <- rust_num (c_ter c); pur <- rust_num (c_pur c);
  loc <- rust_num (c_loc c); sel <- rust_option rust_digest (c_sel c);
  Ok {|
    admit_RequestContext_subj := subj;
    admit_RequestContext_ter := ter;
    admit_RequestContext_pur := pur;
    admit_RequestContext_loc := loc;
    admit_RequestContext_sel := sel;
  |}.
Definition rust_page_request (r : PageRequest) : result admit_PageRequest_t :=
  fac <- rust_digest (requested_fac r);
  Ok {| admit_PageRequest_fac := fac; admit_PageRequest_fallback := fallback r |}.
Definition rust_item (pid : PropId) (ev : EvId) (off len : nat) (preq : option PageRequest) :
  result admit_QuoteItem_t :=
  pid <- rust_num pid; ev <- rust_digest ev; off <- rust_u64 off; len <- rust_u64 len;
  preq <- rust_option rust_page_request preq;
  Ok {|
    admit_QuoteItem_pid := pid;
    admit_QuoteItem_ev := ev;
    admit_QuoteItem_off := off;
    admit_QuoteItem_len := len;
    admit_QuoteItem_preq := preq;
  |}.

(*** One request, asked of the translation and of the gate *)

(* An implementation of Graphemes for any gbw of the model: the premise of A can be met. *)
Definition model_graphemes : boundary_Graphemes_t gbw_type := {|
  boundary_Graphemes_t_boundary := fun gbw win sot eot j => Ok (gbw (absT win) sot eot (num j));
|}.
Lemma model_graphemes_agree gbw : graphemes_agree model_graphemes gbw gbw.
Proof. intros win sot eot j _. reflexivity. Qed.

(* The arguments of GateA.admitQ after the manifest and the policy. These two are the same for
   a whole set, and their values of Rust are built once. *)
Definition request : Type :=
  RequestContext * Time * (PropId * EvId * nat * nat * option PageRequest).
Definition built (r : request) :
  result (admit_RequestContext_t * idris_core_Time_t * admit_QuoteItem_t) :=
  let '(c, t, (pid, ev, off, len, preq)) := r in
  c <- rust_context c; t <- rust_u64 t; s <- rust_item pid ev off len preq; Ok (c, t, s).

(* What the request is, and the image of what is built from it. *)
Definition asked (r : request) : RequestContext * Time * SItem :=
  let '(c, t, (pid, ev, off, len, preq)) := r in (c, t, SQ pid ev off len preq).
Definition image (r : request) : result (RequestContext * Time * SItem) :=
  b <- built r; let '(c, t, s) := b in Ok (absC c, num t, absItem s).

(* The digest that both files of the slice give to their manifest. *)
Definition kid : idris_core_Digest_t := the (rust_digest (tag := DigestTag) (mkId 1)) I.
Definition ask {G} (inst : boundary_Graphemes_t G) (g : G) m pi c t s :=
  admit_admit_q inst (enough_admit m pi) g kid m pi c t s.
Definition translated (p : GateParams) (m : manifest_Manifest_t) (pi : policy_Policy_t)
  (r : request) : result Decision :=
  b <- built r; let '(c, t, s) := b in
  a <- ask model_graphemes (gp_gbw p) m pi c t s; Ok (absD a).
Definition gate (p : GateParams) (m : Manifest) (pi : Policy) (r : request) : Decision :=
  let '(c, t, (pid, ev, off, len, preq)) := r in GateA.admitQ p m pi c t pid ev off len preq.

(*** The examples of the contract, docs/specs/evidence-core-examples.md *)

(* The arguments of admit_q_examples.case: the moment, the selected revision, the entry, off,
   len and the facsimile with the permission to do without a page. *)
Definition contract_inputs : list (nat * option nat * nat * nat * nat * option (nat * bool)) :=
  [ (50, None, 1, 0, 6, None);
    (50, None, 1, 0, 6, Some (40, false));
    (50, None, 1, 0, 16, Some (40, false));
    (50, None, 1, 0, 6, Some (41, true));
    (50, None, 2, 2, 4, None);
    (50, None, 9, 0, 6, None);
    (50, None, 3, 0, 6, None);
    (50, None, 1, 0, 0, None);
    (50, None, 1, 7, 10, None);
    (50, None, 1, 0, 1, None);
    (50, None, 2, 0, 6, None);
    (50, Some 10, 4, 0, 6, None);
    (50, None, 4, 0, 6, None);
    (50, None, 6, 0, 6, None);
    (50, None, 5, 0, 6, None);
    (50, None, 1, 0, 6, Some (41, false));
    (50, None, 1, 0, 6, Some (42, false));
    (50, None, 1, 0, 6, Some (43, false));
    (50, None, 3, 0, 0, None);
    (50, None, 2, 0, 1, None);
    (50, None, 1, 0, 1, Some (41, false));
    (70, None, 1, 0, 16, Some (40, false));
    (70, None, 1, 0, 6, Some (40, false));
    (89, None, 1, 0, 6, None);
    (90, None, 1, 0, 6, None) ].
Definition contract_request
  (i : nat * option nat * nat * nat * nat * option (nat * bool)) : request :=
  let '(t, sel, ev, off, len, f) := i in
  (admit_q_examples.c sel, t, (mkId 1, mkId ev, off, len,
    option_map (fun x => mkPageRequest (mkId (fst x)) (snd x)) f)).
Definition contract : list request := map contract_request contract_inputs.
Definition contract_m : manifest_Manifest_t := the (rust_manifest admit_q_examples.m) I.
Definition contract_pi : policy_Policy_t := the (rust_policy admit_q_examples.pi) I.
Definition contract_answers : list (result Decision) :=
  map (translated admit_q_examples.p contract_m contract_pi) contract.
Definition contract_gate : request -> Decision :=
  gate admit_q_examples.p admit_q_examples.m admit_q_examples.pi.

(* No example of the contract is left out: its lines are those of the inputs above. *)
Example the_inputs_are_all_the_examples_of_the_contract :
  map (fun i => let '(t, sel, ev, off, len, f) := i in
    admit_q_examples.case t sel ev off len f) contract_inputs = admit_q_examples.cases.
Proof. vm_compute. reflexivity. Qed.
(* And the requests are what these lines are about: a line ends with the answer to its
   request. *)
Definition ends_with (tail s : String.string) : bool :=
  let n := String.length tail in String.eqb tail (String.substring (String.length s - n) n s).
Example the_lines_of_the_contract_end_with_the_answers :
  map (fun x => ends_with (String.append " : "%string
      (admit_q_examples.outcome (contract_gate (fst x)))) (snd x))
    (combine contract admit_q_examples.cases) = repeat true 25.
Proof. vm_compute. reflexivity. Qed.

Example the_values_built_for_the_contract_are_its_values :
  absM contract_m = admit_q_examples.m /\ absP contract_pi = admit_q_examples.pi /\
  map image contract = map (fun r => Ok (asked r)) contract.
Proof. vm_compute. repeat split. Qed.
Example the_answers_on_the_contract_are_those_of_the_gate :
  contract_answers = map (fun r => Ok (contract_gate r)) contract.
Proof. vm_compute. reflexivity. Qed.
Example the_contract_has_every_refusal :
  forall w : admit_QuoteRefusal_t, In (Ok (DW (absW w))) contract_answers.
Proof. intro w. vm_compute. destruct w; tauto. Qed.

(*** The set admit_q *)

(* A case is ev, off, len and the outcome of the gate, as in ExamplesComposition.v of W12. *)
Definition set_request (case : list nat) : request :=
  (admit_q.c, 10, (mkId 1, mkId (nth 0 case 0), nth 1 case 0, nth 2 case 0, None)).
Definition set : list request := map set_request admit_q.cases.
Definition set_m : manifest_Manifest_t := the (rust_manifest admit_q.m) I.
Definition set_pi : policy_Policy_t := the (rust_policy admit_q.pi) I.
Definition set_gate : request -> Decision := gate admit_q.p admit_q.m admit_q.pi.

Example the_requests_are_those_of_the_set : length set = 216 /\
  map (fun case => firstn 3 case ++ admit_q.outcome (set_gate (set_request case)))
    admit_q.cases = admit_q.cases.
Proof. vm_compute. split; reflexivity. Qed.
Example the_values_built_for_the_set_are_its_values :
  absM set_m = admit_q.m /\ absP set_pi = admit_q.pi /\
  map image set = map (fun r => Ok (asked r)) set.
Proof. vm_compute. repeat split. Qed.
Example the_answers_on_the_set_are_those_of_the_gate :
  map (translated admit_q.p set_m set_pi) set = map (fun r => Ok (set_gate r)) set.
Proof. vm_compute. reflexivity. Qed.

(*** The order of the pages and of the Anchors *)

(* Four scalars on the pages 1, 1, 2, 1. The addresses of the Anchors differ in different
   bytes, 256 being the greatest one with the least last byte, and are not in their order. *)
Definition pages_model : Manifest :=
  mkManifest 1 [admit_q_examples.entry 1 10 [60] [65; 66; 67; 68] [62] []]
    [ admit_q_examples.anchor 4 100 1 40 1 verified;
      admit_q_examples.anchor 256 101 1 40 1 verified;
      admit_q_examples.anchor 3 102 1 40 2 verified;
      admit_q_examples.anchor 1 103 1 40 1 verified ].
Definition pages_m : manifest_Manifest_t := the (rust_manifest pages_model) I.
Definition pages_request : request := contract_request (50, None, 1, 0, 4, Some (40, false)).

Example a_page_may_return_and_the_anchors_are_in_the_order_of_their_numbers :
  absM pages_m = pages_model /\
  translated admit_q_examples.p pages_m contract_pi pages_request =
    Ok (gate admit_q_examples.p pages_model admit_q_examples.pi pages_request) /\
  match gate admit_q_examples.p pages_model admit_q_examples.pi pages_request with
  | DQ q => q_page q = Verified (mkId 40) (map mkId [1; 2; 1]) (map mkId [1; 3; 4; 256])
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(*** The premises of A3 and A4 *)

(* A manifest that G2 accepts and an answer that is a quote with pages: neither goal is empty. *)
Definition with_pages : request := contract_request (50, None, 1, 0, 16, Some (40, false)).
Example the_premises_of_A3_and_A4_hold_with_a_quote_with_pages :
  let p := admit_q_examples.p in
  graphemes_agree model_graphemes (gp_gbw p) (gp_gbw p) /\ kid_agrees p kid contract_m /\
  ManifestSpec.WF_K (gp_scheme p) (gp_gbw p) (absM contract_m) /\
  ManifestSpec.K1 (absM contract_m) /\
  match translated p contract_m contract_pi with_pages with
  | Ok (DQ q) => q_page q = Verified (mkId 40) (map mkId [7; 8]) (map mkId [51; 52])
  | _ => False
  end.
Proof.
  intro p.
  assert (K : ManifestSpec.WF_K (gp_scheme p) (gp_gbw p) (absM contract_m)).
  { apply ManifestRefl.L3_5. vm_compute. reflexivity. }
  split; [apply model_graphemes_agree|]. split; [vm_compute; reflexivity|].
  split; [exact K|]. split; [exact (proj1 K)|]. vm_compute. reflexivity.
Qed.

(*** The edges of u64 *)

(* A number near 2^64 is not computed in nat. The translation is computed on the number itself;
   the gate is computed with a variable in its place, and the variable is then the number. *)
Abbreviation small n := (digest (repeat 0 30 ++ [0; n])) (only parsing).
Definition edge_entry (base : u64) : manifest_Entry_t := {|
  manifest_Entry_id := small 1;
  manifest_Entry_rev := small 10;
  manifest_Entry_rlen := None;
  manifest_Entry_obj := small 20;
  manifest_Entry_base := base;
  manifest_Entry_txt := text [65; 66; 67; 68];
  manifest_Entry_cl := vec [];
  manifest_Entry_cr := vec [];
  manifest_Entry_att := vec [];
  manifest_Entry_orig := small 30;
|}.
Definition edge_m (base : u64) : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec [edge_entry base];
  manifest_Manifest_anchors := vec [];
|}.
Definition edge_pi (iss delta until : u64) : policy_Policy_t := {|
  policy_Policy_pid := small 40;
  policy_Policy_iss := iss;
  policy_Policy_delta := delta;
  policy_Policy_rules := vec [{|
    policy_Rule_rid := 1%u64;
    policy_Rule_eff := Policy_Effect_Allow;
    policy_Rule_subj := Policy_Pat_Any;
    policy_Rule_obj := Policy_Pat_Any;
    policy_Rule_ter := Policy_Pat_Any;
    policy_Rule_pur := Policy_Pat_Any;
    policy_Rule_op := Idris_core_Op_Citation;
    policy_Rule_prv := Policy_Pat_Any;
    policy_Rule_basis := 1%u64;
    policy_Rule_from := 0%u64;
    policy_Rule_until := until;
  |}];
  policy_Policy_rvb := vec [];
  policy_Policy_rvo := vec [];
  policy_Policy_rve := vec [];
  policy_Policy_rva := vec [];
  policy_Policy_auth := vec [];
|}.
Definition edge_c : admit_RequestContext_t := the (rust_context admit_q.c) I.
(* The span is 1 and 3, its end in the revision is base + 4. *)
Definition edge_s (preq : option admit_PageRequest_t) : admit_QuoteItem_t := {|
  admit_QuoteItem_pid := 1%u64;
  admit_QuoteItem_ev := small 1;
  admit_QuoteItem_off := 1%u64;
  admit_QuoteItem_len := 3%u64;
  admit_QuoteItem_preq := preq;
|}.
Definition edge_quote (aoff vu : u64) : admit_QuoteOut_t := {|
  admit_QuoteOut_pid := 1%u64;
  admit_QuoteOut_txt := text [66; 67; 68];
  admit_QuoteOut_ev := small 1;
  admit_QuoteOut_off := 1%u64;
  admit_QuoteOut_len := 3%u64;
  admit_QuoteOut_rev := small 10;
  admit_QuoteOut_obj := small 20;
  admit_QuoteOut_orig := small 30;
  admit_QuoteOut_aoff := aoff;
  admit_QuoteOut_kid := kid;
  admit_QuoteOut_ppid := small 40;
  admit_QuoteOut_page := Admit_PageState_NoClaim;
  admit_QuoteOut_vu := vu;
|}.
(* The gate of the set: every position is a boundary. The moment is 50. *)
Abbreviation edge_answer m pi s :=
  (ask model_graphemes (gp_gbw admit_q.p) m pi edge_c 50%u64 s) (only parsing).
Abbreviation edge_model m pi s :=
  (model_answer admit_q.p m pi edge_c 50%u64 s) (only parsing).

(* The same manifest and policy in the model, with natural numbers for the scalars. *)
Definition edge_model_m (base : nat) : Manifest := mkManifest 1
  [mkEntry (mkId 1) (mkId 10) None (mkId 20) base [65; 66; 67; 68] [] [] [] (mkId 30)] [].
Definition edge_model_pi (iss delta until : nat) : Policy := mkPolicy (mkId 40) iss delta
  [mkRule (mkId 1) AllowRule Any Any Any Any citation Any (mkId 1) 0 until] [] [] [] [] [].

Lemma edge_quoted base iss delta until aoff vu :
  50 < num until -> num aoff = num base + 1 ->
  num vu = Nat.min (num until) (num iss + num delta) ->
  edge_model (edge_m base) (edge_pi iss delta until) (edge_s None) =
    DQ (absQ (edge_quote aoff vu)).
Proof.
  intros T A V. unfold model_answer, absQ, edge_quote.
  cbn [admit_QuoteOut_aoff admit_QuoteOut_vu]. rewrite A, V.
  change (absM (edge_m base)) with (edge_model_m (num base)).
  change (absP (edge_pi iss delta until)) with
    (edge_model_pi (num iss) (num delta) (num until)).
  replace (num until) with (51 + (num until - 51)) by lia.
  generalize (num base) (num iss) (num delta) (num until - 51). intros. reflexivity.
Qed.
Lemma edge_without_a_page base iss delta until fac :
  50 < num until ->
  edge_model (edge_m base) (edge_pi iss delta until)
    (edge_s (Some {| admit_PageRequest_fac := fac; admit_PageRequest_fallback := false |})) =
    DW unverified_page.
Proof.
  intro T. unfold model_answer.
  change (absM (edge_m base)) with (edge_model_m (num base)).
  change (absP (edge_pi iss delta until)) with
    (edge_model_pi (num iss) (num delta) (num until)).
  replace (num until) with (51 + (num until - 51)) by lia.
  generalize (num base) (num iss) (num delta) (num until - 51). intros. reflexivity.
Qed.

(* An (in)equation of num is one of integers, and those are computed. The lemma is chosen by
   the form of the goal: a wrong one can be refused only after num is computed. *)
Ltac in_Z :=
  lazymatch goal with
  | |- _ = _ => apply Nat2Z.inj
  | |- _ < _ => apply (proj2 (Nat2Z.inj_lt _ _))
  | |- _ <= _ => apply (proj2 (Nat2Z.inj_le _ _))
  end;
  rewrite ?Nat2Z.inj_add, ?num_Z; vm_compute; first [reflexivity | discriminate].

(* The span ends at 2^64: the first end that is not a u64. *)
Definition far : manifest_Manifest_t := edge_m 18446744073709551612%u64.
Definition pi_90 : policy_Policy_t := edge_pi 0%u64 100%u64 90%u64.
Definition page_40 : option admit_PageRequest_t :=
  Some {| admit_PageRequest_fac := small 40; admit_PageRequest_fallback := false |}.
Lemma far_ends_beyond_u64 preq : exists e, found (edge_s preq) far e /\
  (2 ^ 64 <= to_Z e.(manifest_Entry_base) + to_Z (edge_s preq).(admit_QuoteItem_off) +
    to_Z (edge_s preq).(admit_QuoteItem_len))%Z.
Proof.
  exists (edge_entry 18446744073709551612%u64). split; vm_compute; [reflexivity|discriminate].
Qed.

Example an_end_at_2_64_is_bad_span_where_the_gate_quotes :
  edge_answer far pi_90 (edge_s None) =
    Ok (Core_result_Result_Err Admit_QuoteRefusal_BadSpan) /\
  (exists q, edge_model far pi_90 (edge_s None) = DQ q) /\
  beyond_u64 admit_q.p far pi_90 edge_c 50%u64 (edge_s None).
Proof.
  assert (Q : exists q, edge_model far pi_90 (edge_s None) = DQ q).
  { eexists. apply (edge_quoted _ _ _ _ 18446744073709551613%u64 90%u64); in_Z. }
  split; [vm_compute; reflexivity|]. split; [exact Q|].
  split; [apply far_ends_beyond_u64|left; exact Q].
Qed.
Example an_end_at_2_64_is_bad_span_where_the_gate_has_no_page :
  edge_answer far pi_90 (edge_s page_40) =
    Ok (Core_result_Result_Err Admit_QuoteRefusal_BadSpan) /\
  edge_model far pi_90 (edge_s page_40) = DW unverified_page /\
  beyond_u64 admit_q.p far pi_90 edge_c 50%u64 (edge_s page_40).
Proof.
  assert (W : edge_model far pi_90 (edge_s page_40) = DW unverified_page).
  { apply edge_without_a_page. in_Z. }
  split; [vm_compute; reflexivity|]. split; [exact W|].
  split; [apply far_ends_beyond_u64|right; exact W].
Qed.

(* One scalar less, and the answer is the quote of the gate. *)
Example an_end_at_2_64_minus_1_is_quoted :
  let m := edge_m 18446744073709551611%u64 in
  let q := edge_quote 18446744073709551612%u64 90%u64 in
  edge_answer m pi_90 (edge_s None) = Ok (Core_result_Result_Ok q) /\
  edge_model m pi_90 (edge_s None) = DQ (absQ q).
Proof. split; [vm_compute; reflexivity|]. apply edge_quoted; in_Z. Qed.

(* iss + delta is 2^64, and the deadline is that of the rule: 90 or the last moment of u64. *)
Example a_policy_may_end_beyond_u64 :
  let pi := edge_pi 1%u64 18446744073709551615%u64 in
  let last := 18446744073709551615%u64 in
  edge_answer (edge_m 100%u64) (pi 90%u64) (edge_s None) =
    Ok (Core_result_Result_Ok (edge_quote 101%u64 90%u64)) /\
  edge_model (edge_m 100%u64) (pi 90%u64) (edge_s None) =
    DQ (absQ (edge_quote 101%u64 90%u64)) /\
  edge_answer (edge_m 100%u64) (pi last) (edge_s None) =
    Ok (Core_result_Result_Ok (edge_quote 101%u64 last)) /\
  edge_model (edge_m 100%u64) (pi last) (edge_s None) = DQ (absQ (edge_quote 101%u64 last)).
Proof.
  split; [vm_compute; reflexivity|].
  split; [apply edge_quoted; [in_Z|in_Z|rewrite Nat.min_l; [reflexivity|in_Z]]|].
  split; [vm_compute; reflexivity|].
  apply edge_quoted; [in_Z|in_Z|rewrite Nat.min_l; [reflexivity|in_Z]].
Qed.

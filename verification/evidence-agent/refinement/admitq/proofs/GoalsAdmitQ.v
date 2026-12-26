(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: the statements of the goals R4, R5, Pol, Bnd, Pag and A of rocq/W13_STATUS.md, "Цели".
   Statements only: each is a Prop to be proved in 13.2-13.5, and nothing here says that it
   holds. The functions policy_*, boundary_*, page_* and admit_* are those of gen/.

   A loop of gen/ has a bound k on its iterations. A goal about a function with loops names one
   result and says that every k from a stated length on gives it: so the function ends, does
   not panic, and the answer does not depend on k. *)
From Stdlib Require Import ZArith List.
From Idris Require Types ManifestSpec ManifestAlg PolicyTypes PolicyAlg BoundaryAlg PageAlg
  W2Types AdmissibleA GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ.

(*** R. Representation *)

(* Two values of Rust with one image are one value, so an equation about the image of the
   answer determines the answer. *)
Definition R4_policy : Prop := forall p p', absP p = absP p' -> p = p'.
Definition R4_context : Prop := forall c c', absC c = absC c' -> c = c'.
Definition R4_item : Prop := forall s s', absItem s = absItem s' -> s = s'.
Definition R4_quote : Prop := forall q q', absQ q = absQ q' -> q = q'.
Definition R4_refusal : Prop := forall w w', absW w = absW w' -> w = w'.
Definition R4_answer : Prop := forall r r', absD r = absD r' -> r = r'.

Definition R5_cmp : Prop := forall d d' : idris_core_Digest_t,
  exists o, idris_core_Digest_Insts_CoreCmpOrd_cmp d d' = Ok o /\
    absOrdering o = Nat.compare (digest_num d) (digest_num d').
Definition R5_op : Prop := forall o o' : idris_core_Op_t,
  exists c c', idris_core_Op_code o = Ok c /\ idris_core_Op_code o' = Ok c' /\
    (scalar_eqb c c' = true <-> o = o').

(*** Lengths of the input, for the bounds k *)

Definition vlen {T} (v : alloc_vec_Vec T) : nat := length (alloc_vec_Vec_to_list v).
Definition pat_size {T} (p : policy_Pat_t T) : nat :=
  match p with Policy_Pat_Any => 0 | Policy_Pat_OneOf l => vlen l end.
Definition rule_size (r : policy_Rule_t) : nat :=
  pat_size r.(policy_Rule_subj) + pat_size r.(policy_Rule_obj) + pat_size r.(policy_Rule_ter) +
  pat_size r.(policy_Rule_pur) + pat_size r.(policy_Rule_prv).
Definition policy_size (pi : policy_Policy_t) : nat :=
  vlen pi.(policy_Policy_rules) +
  list_sum (map rule_size (alloc_vec_Vec_to_list pi.(policy_Policy_rules))) +
  vlen pi.(policy_Policy_rvb) + vlen pi.(policy_Policy_rvo) +
  vlen pi.(policy_Policy_rve) + vlen pi.(policy_Policy_rva).
Definition entry_size (e : manifest_Entry_t) : nat :=
  vlen e.(manifest_Entry_cl) + vlen e.(manifest_Entry_txt) + vlen e.(manifest_Entry_cr) +
  vlen e.(manifest_Entry_att).
(* The Anchors twice: the search of the next address is a loop in a loop over them. *)
Definition manifest_size (m : manifest_Manifest_t) : nat :=
  length (entries_of m) + list_sum (map entry_size (entries_of m)) +
  2 * vlen m.(manifest_Manifest_anchors).

(*** Pol. The policy *)

(* One statement for the four lists of revocations of a policy. *)
Definition revoked_agrees {T tag} (inst : core_cmp_PartialEq_t T T) (f : T -> Types.Id tag) :
  Prop := forall k (l : slice (T * idris_core_Time_t)) x t,
  S (length (slice_to_list l)) <= k ->
  policy_revoked inst k l x t =
    Ok (PolicyAlg.revokedb (absRev f (slice_to_list l)) (f x) (num t)).
Definition Pol1 : Prop :=
  revoked_agrees (tag := Types.BasisTag) idris_core_BasisId_Insts_CoreCmpPartialEqBasisId absNum /\
  revoked_agrees (tag := Types.RevTag) idris_core_RevId_Insts_CoreCmpPartialEqRevId absDigest /\
  revoked_agrees (tag := Types.EvTag) idris_core_EvId_Insts_CoreCmpPartialEqEvId absDigest /\
  revoked_agrees (tag := Types.AnchorTag) idris_core_AnchorId_Insts_CoreCmpPartialEqAnchorId
    absDigest.

Definition Pol2 : Prop := forall pi rq,
  exists d, absDecision d = PolicyAlg.eval (absP pi) (absReq rq) /\
    forall k, S (policy_size pi) <= k -> policy_eval k pi rq = Ok d.

(* Without the premise the cap 2^64 - 1 of Rust could be less than the deadline of the model. *)
Definition Pol3 : Prop := forall pi rq ev (used : slice idris_core_AnchorId_t),
  (exists k, policy_eval k pi rq = Ok Policy_PolicyDecision_Allow) \/
    (to_Z pi.(policy_Policy_iss) + to_Z pi.(policy_Policy_delta) < 2 ^ 64)%Z ->
  exists vu, num vu = PolicyAlg.leaseQ (absP pi) (absReq rq) (absId ev)
      (map absDigest (slice_to_list used)) /\
    forall k, S (policy_size pi + length (slice_to_list used)) <= k ->
      policy_lease_q k pi rq ev used = Ok vu.

(*** Bnd. The boundaries *)

(* cl, txt and cr together are a possible length of a Vec. *)
Definition window_fits (e : manifest_Entry_t) : Prop :=
  (Z.of_nat (vlen e.(manifest_Entry_cl) + vlen e.(manifest_Entry_txt) +
    vlen e.(manifest_Entry_cr)) <= usize_max)%Z.

Definition Bnd1 : Prop := forall e, window_fits e ->
  exists w, absText w.(boundary_Window_win) = ManifestSpec.win (absE e) /\
    w.(boundary_Window_sot) = ManifestSpec.sotb (absE e) /\
    w.(boundary_Window_eot) = ManifestSpec.eotb (absE e) /\
    forall k, S (entry_size e) <= k -> boundary_window k e = Ok w.

(* The premise about the implementation of Graphemes, which does not exist yet: on every window
   and every position up to its end it answers, as the parameter gbw of the model. *)
Definition graphemes_agree {G} (inst : boundary_Graphemes_t G) (g : G) (gbw : Types.gbw_type) :
  Prop := forall (win : slice char) sot eot (j : usize),
  num j <= length (slice_to_list win) ->
  inst.(boundary_Graphemes_t_boundary) g win sot eot j = Ok (gbw (absT win) sot eot (num j)).

Definition Bnd2 : Prop := forall G (inst : boundary_Graphemes_t G) g gbw e w i,
  graphemes_agree inst g gbw ->
  (exists k, boundary_window k e = Ok w) ->
  num i <= vlen e.(manifest_Entry_txt) ->
  exists b, absBoundary b = BoundaryAlg.bstat gbw (absE e) (num i) /\
    forall k, S (entry_size e) <= k -> boundary_bstat inst k g e w i = Ok b.

(*** Pag. The pages *)

(* The model takes the length of the span, Rust its end. *)
Definition cover_size (m : manifest_Manifest_t) (pi : policy_Policy_t) (start stop : u64) : nat :=
  2 * vlen m.(manifest_Manifest_anchors) + vlen pi.(policy_Policy_rva) + (num stop - num start).

Definition Pag1 : Prop := forall m pi t rev fac (start stop : u64), num start < num stop ->
  exists c,
    option_map (fun v => map absNum (alloc_vec_Vec_to_list v)) c.(page_Cover_pages) =
      option_map fst (PageAlg.cover (absM m) (absP pi) (num t) (absDigest rev) (absDigest fac)
        (num start) (num stop - num start)) /\
    forall k, 2 + cover_size m pi start stop <= k ->
      page_cover k m pi t rev fac start stop = Ok c.
Definition Pag2 : Prop := forall m pi t rev fac (start stop : u64), num start < num stop ->
  exists c,
    map absDigest (alloc_vec_Vec_to_list c.(page_Cover_used)) =
      PageAlg.used (absM m) (absP pi) (num t) (absDigest rev) (absDigest fac)
        (num start) (num stop - num start) /\
    forall k, 2 + cover_size m pi start stop <= k ->
      page_cover k m pi t rev fac start stop = Ok c.

(*** A. The whole function *)

(* The answer of the model to the same input. *)
Definition model_answer (p : W2Types.GateParams) (m : manifest_Manifest_t) (pi : policy_Policy_t)
  (c : admit_RequestContext_t) (t : idris_core_Time_t) (s : admit_QuoteItem_t) :
  W2Types.Decision :=
  GateA.admitQ p (absM m) (absP pi) (absC c) (num t)
    (absNum s.(admit_QuoteItem_pid)) (absId s.(admit_QuoteItem_ev))
    (num s.(admit_QuoteItem_off)) (num s.(admit_QuoteItem_len))
    (option_map absPreq s.(admit_QuoteItem_preq)).

(* The digest passed for m is the one that the model computes. *)
Definition kid_agrees (p : W2Types.GateParams) (kid : idris_core_Digest_t) m : Prop :=
  absDigest kid = W2Types.gp_kid p (absM m).

(* The entry of the request; `enough` iterations of lookup suffice by L1. *)
Definition found (s : admit_QuoteItem_t) m (e : manifest_Entry_t) : Prop :=
  manifest_lookup (enough m) s.(admit_QuoteItem_ev) m = Ok (Some e).

Definition enough_admit (m : manifest_Manifest_t) (pi : policy_Policy_t) : nat :=
  2 + manifest_size m + policy_size pi.

(* The premise about kid is not needed here. *)
Definition A1 : Prop := forall G (inst : boundary_Graphemes_t G) g p kid m pi c t s,
  graphemes_agree inst g (W2Types.gp_gbw p) ->
  (forall e, found s m e -> window_fits e) ->
  exists r, forall k, enough_admit m pi <= k -> admit_admit_q inst k g kid m pi c t s = Ok r.

(* The one difference from the model: the end of the span in the revision exceeds u64, and the
   model gives a quote or refuses only for the pages. *)
Definition beyond_u64 (p : W2Types.GateParams) m pi c t s : Prop :=
  (exists e, found s m e /\
    (2 ^ 64 <= to_Z e.(manifest_Entry_base) + to_Z s.(admit_QuoteItem_off) +
      to_Z s.(admit_QuoteItem_len))%Z) /\
  ((exists q, model_answer p m pi c t s = W2Types.DQ q) \/
    model_answer p m pi c t s = W2Types.DW W2Types.unverified_page).

(* For every k with which the function returns, not only from enough_admit on. *)
Definition A2 : Prop := forall G (inst : boundary_Graphemes_t G) g p kid m pi c t s k r,
  graphemes_agree inst g (W2Types.gp_gbw p) ->
  kid_agrees p kid m ->
  admit_admit_q inst k g kid m pi c t s = Ok r ->
  (~ beyond_u64 p m pi c t s -> absD r = model_answer p m pi c t s) /\
  (beyond_u64 p m pi c t s -> r = Core_result_Result_Err Admit_QuoteRefusal_BadSpan).

(* After G2, with the parameters that G2 uses, neither the window nor the end of the span needs
   a premise. *)
Definition A3 : Prop := forall G (inst : boundary_Graphemes_t G) g p kid m pi c t s,
  graphemes_agree inst g (W2Types.gp_gbw p) ->
  kid_agrees p kid m ->
  ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
  exists r, absD r = model_answer p m pi c t s /\
    forall k, enough_admit m pi <= k -> admit_admit_q inst k g kid m pi c t s = Ok r.

Definition A4 : Prop := forall G (inst : boundary_Graphemes_t G) g p kid m pi c t s k q,
  graphemes_agree inst g (W2Types.gp_gbw p) ->
  kid_agrees p kid m ->
  ManifestSpec.K1 (absM m) ->
  admit_admit_q inst k g kid m pi c t s = Ok (Core_result_Result_Ok q) ->
  AdmissibleA.AdmQ p (absM m) (absP pi) (absC c) (num t) (absItem s) (absQ q).

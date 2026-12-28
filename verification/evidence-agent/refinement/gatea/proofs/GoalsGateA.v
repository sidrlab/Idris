(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: the statements of the goals R6, Snp, Gat and U of rocq/W15_STATUS.md, "Цели".
   Statements only: each is a Prop to be proved in 15.2-15.5, and nothing here says that it
   holds. The functions snapshot_*, gate_* and page_contains are those of gen/.

   A loop of gen/ has a bound k on its iterations. A goal about a function with loops names one
   result and says that every k from a stated length on gives it: so the function ends, does
   not panic, and the answer does not depend on k. The lengths are sums over the input, larger
   than needed. *)
From Stdlib Require Import ZArith List Bool.
Import ListNotations.
From Idris Require Types TextSpec ManifestSpec ManifestAlg PolicyAlg W2Types InputAlg
  AdmissibleA GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA.

(*** R. Representation *)

(* As R4: an equation about the image of the answer determines the answer. *)
Definition R6_skeleton : Prop := forall sk sk', absSk sk = absSk sk' -> sk = sk'.
Definition R6_unit : Prop := forall u u', absUnit u = absUnit u' -> u = u'.

(*** The premises that admit_q did not need *)

(* A digest of the scheme has 32 bytes, as every digest of Rust. *)
Definition digests_agree (s : Types.Scheme) : Prop := Types.hash_bytes s = 32.

(* The length in bytes of every text of the manifest fits into u64. K8 asks for it, the code
   does not check it. *)
Definition texts_fit (m : manifest_Manifest_t) : Prop :=
  (forall e, In e (Types.entries (absM m)) ->
    TextSpec.bounded (TextSpec.utf8len (Types.txt e)) /\
    TextSpec.bounded (TextSpec.utf8len (Types.cl e)) /\
    TextSpec.bounded (TextSpec.utf8len (Types.cr e))) /\
  (forall a, In a (Types.anchors (absM m)) ->
    TextSpec.bounded (TextSpec.utf8len (Types.label a))).

(*** Snp. The manifest, step G2 *)

(* The conditions of the model are about a manifest: that of these entries and Anchors. *)
Definition listing (l : list manifest_Entry_t) (a : list manifest_Anchor_t) : Types.Manifest :=
  Types.mkManifest 0 (map absE l) (map absA a).
Definition K3_of (e : manifest_Entry_t) : bool := ManifestAlg.k3b (listing [e] []).

Definition listed_is_In {T} (inst : core_cmp_PartialEq_t T T) : Prop :=
  forall (l : slice T) x, exists b, (b = true <-> In x (slice_to_list l)) /\
    forall k, S (length (slice_to_list l)) <= k -> snapshot_listed inst k l x = Ok b.
Definition Snp1 : Prop :=
  listed_is_In idris_core_RuleId_Insts_CoreCmpPartialEqRuleId /\
  listed_is_In idris_core_PropId_Insts_CoreCmpPartialEqPropId /\
  listed_is_In idris_core_AnchorId_Insts_CoreCmpPartialEqAnchorId.

(* No premise about the length of the window: K3 bounds it. *)
Definition Snp2 : Prop := forall e, exists o,
  match o with
  | Some f => K3_of e = true /\ frame_of e f
  | None => K3_of e = false
  end /\
  forall k, S (entry_size e) <= k -> snapshot_frame k e = Ok o.

(* The positions of both windows, their ends included. *)
Definition Snp3 : Prop := forall G (inst : boundary_Graphemes_t G) g gbw e e' f f',
  graphemes_agree inst g gbw ->
  K3_of e = true -> K3_of e' = true -> frame_of e f -> frame_of e' f' ->
  exists b,
    (b = true <-> forall p,
      ManifestAlg.inside_closed (absE e) p = true ->
      ManifestAlg.inside_closed (absE e') p = true ->
      ManifestAlg.agree_at (absE e) (absE e') p = true /\
      ManifestAlg.agree_answer gbw (absE e) (absE e') p = true) /\
    forall k, 2 + entry_size e <= k -> snapshot_overlap_agrees inst k g f f' = Ok b.

Definition entries_size (l : list manifest_Entry_t) : nat :=
  length l + list_sum (map entry_size l).

(* K1 of the entries, K3, K4 and K7(c), as the model decides them: over all ordered pairs, an
   entry with itself among them. *)
Definition entries_ok (gbw : Types.gbw_type) (l : list manifest_Entry_t) : bool :=
  let m := listing l [] in
  ManifestAlg.k1b m && (ManifestAlg.k3b m && (ManifestAlg.k4b m &&
    ManifestAlg.pairb (ManifestAlg.k7cpair gbw) (Types.entries m))).
Definition Snp4 : Prop := forall G (inst : boundary_Graphemes_t G) g gbw
  (l : slice manifest_Entry_t),
  graphemes_agree inst g gbw ->
  exists o,
    match o with
    | Some v => entries_ok gbw (slice_to_list l) = true /\
        Forall2 frame_of (slice_to_list l) (alloc_vec_Vec_to_list v)
    | None => entries_ok gbw (slice_to_list l) = false
    end /\
    forall k, 4 + 2 * entries_size (slice_to_list l) <= k -> snapshot_frames inst k g l = Ok o.

(* For one entry e; K7(a) and K7(b) of the model are this for every entry of the manifest. *)
Definition Snp5 : Prop := forall G (inst : boundary_Graphemes_t G) g gbw e l
  (v : slice snapshot_Frame_t),
  graphemes_agree inst g gbw ->
  Forall2 frame_of l (slice_to_list v) ->
  forall k, 3 + vlen e.(manifest_Entry_att) + length l <= k ->
    snapshot_attested inst k g e v =
      Ok (ManifestAlg.k7a (listing [e] []) &&
          forallb (ManifestAlg.k7bpair gbw (absE e)) (map absE l)).

(* K1 of the Anchors and K5. *)
Definition Snp6 : Prop := forall (a : slice manifest_Anchor_t) l (v : slice snapshot_Frame_t),
  Forall2 frame_of l (slice_to_list v) ->
  forall k, 3 + 2 * length (slice_to_list a) + length l <= k ->
    snapshot_anchored k a v =
      Ok (ManifestAlg.k1b (listing [] (slice_to_list a)) &&
          ManifestAlg.k5b (listing l (slice_to_list a))).

Definition Snp7 : Prop := forall G (inst : boundary_Graphemes_t G) g s gbw m,
  graphemes_agree inst g gbw -> digests_agree s -> texts_fit m ->
  forall k, 4 + 2 * manifest_size m <= k ->
    snapshot_well_formed inst k g m = Ok (ManifestAlg.wf_K s gbw (absM m)).

(*** Gat. The other steps *)

Definition Gat1 : Prop := forall s pi, digests_agree s ->
  forall k, 2 + 2 * policy_size pi <= k ->
    gate_valid_policy k pi = Ok (PolicyAlg.wf_policy s (absP pi)).

(* Without a premise: the sum iss + delta may exceed u64. *)
Definition Gat2 : Prop := forall pi t,
  page_contains pi.(policy_Policy_iss) pi.(policy_Policy_delta) t =
    Ok (PolicyAlg.fresh (absP pi) (num t)).

(* G6, and G5, which has no code. *)
Definition Gat3 : Prop := forall s, digests_agree s ->
  (forall n_max sk k, 2 + 2 * vlen sk.(gate_Skeleton_items) <= k ->
    gate_valid_skeleton k n_max sk = Ok (InputAlg.wf_unit s (num n_max) (absSk sk))) /\
  (forall c, InputAlg.wf_c s (absC c) = true).

(* The items of the model are the two passes of GateA.gate_a; its environment, payload and
   rows of quotes, which only translations read, are arbitrary. *)
Definition Gat4 : Prop := forall G (inst : boundary_Graphemes_t G) g p kid m pi c t
  (l : slice gate_SkeletonItem_t),
  graphemes_agree inst g (W2Types.gp_gbw p) ->
  kid_agrees p kid m ->
  ManifestSpec.WF_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) ->
  exists v,
    (forall e payload qs, map absOut (alloc_vec_Vec_to_list v) =
      map (GateA.release_item p e payload qs)
        (map (GateA.plan_item p (absM m) (absP pi) (absC c) (num t))
          (map absSItem (slice_to_list l)))) /\
    forall k, 1 + length (slice_to_list l) + enough_admit m pi <= k ->
      gate_decide inst k g kid m pi c t l = Ok v.

(*** U. The whole function *)

Definition skeleton_size (sk : option gate_Skeleton_t) : nat :=
  match sk with Some sk => vlen sk.(gate_Skeleton_items) | None => 0 end.
Definition enough_gate (m : manifest_Manifest_t) (pi : policy_Policy_t)
  (sk : option gate_Skeleton_t) : nat :=
  4 + 2 * (manifest_size m + policy_size pi + skeleton_size sk).

(* The premises: about g, kid, N_max, the texts of m and the scheme. That about sk is
   `decoded` below. *)
Definition gate_premises {G} (inst : boundary_Graphemes_t G) (g : G) (p : W2Types.GateParams)
  (n_max : u64) (kid : idris_core_Digest_t) (m : manifest_Manifest_t) : Prop :=
  graphemes_agree inst g (W2Types.gp_gbw p) /\
  kid_agrees p kid m /\
  num n_max = W2Types.gp_nmax p /\
  texts_fit m /\
  digests_agree (W2Types.gp_scheme p).

(* sk of Rust is what the model decodes from the bytes of the unit u. *)
Definition decoded (p : W2Types.GateParams) (u : W2Types.RawUnit) (sk : option gate_Skeleton_t) :
  Prop := W2Types.gp_dec_sk p (W2Types.sb u) = option_map absSk sk.

(* The environment of the model: h, the policies before pi, and o, the records of the PEP, are
   not passed to Rust. *)
Definition env (m : manifest_Manifest_t) (pi : policy_Policy_t) (h : list PolicyTypes.Policy)
  (o : list W2Types.PepRecord) (c : admit_RequestContext_t) (t : idris_core_Time_t) :
  W2Types.Env := W2Types.mkEnv (absM m) (absP pi) h o (absC c) (num t).

(* One r for all h, o and u: they do not change the answer. *)
Definition U1 : Prop := forall G (inst : boundary_Graphemes_t G) g p n_max kid m pi c t sk,
  gate_premises inst g p n_max kid m ->
  exists r,
    (forall h o u, decoded p u sk -> absUnit r = GateA.gate_a p (env m pi h o c t) u) /\
    forall k, enough_gate m pi sk <= k ->
      gate_gate_a inst k g n_max kid m pi c t sk = Ok r.

Definition U2 : Prop := forall G (inst : boundary_Graphemes_t G) g p n_max kid m pi c t sk h o u
  k r,
  gate_premises inst g p n_max kid m ->
  decoded p u sk ->
  enough_gate m pi sk <= k ->
  gate_gate_a inst k g n_max kid m pi c t sk = Ok r ->
  AdmissibleA.Admissible_a p (env m pi h o c t) u (absUnit r).

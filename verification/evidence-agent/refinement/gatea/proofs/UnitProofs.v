(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proofs of the goals U of GoalsGateA.v about gate_gate_a of gen/, put together from Snp7
   and Gat. The order of the steps, which a mutant changes, is compared with that of the model
   inside U1. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
From Idris Require Types ManifestAlg ManifestRefl PolicyAlg W2Types InputAlg GateA GateASound.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA GateProofs ManifestProofs.

Theorem U1_holds : U1.
Proof.
  intros G inst g p n_max kid m pi c t sk (Agree & Kid & Max & Texts & D).
  (* G1 *)
  destruct sk as [sk|].
  2: { exists (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_MalformedUnit). split; [|reflexivity].
    intros h o u Dec. unfold GateA.gate_a. rewrite Dec. reflexivity. }
  set (header := {|
    gate_UnitHeader_uid := sk.(gate_Skeleton_uid);
    gate_UnitHeader_kid := kid;
    gate_UnitHeader_ppid := pi.(policy_Policy_pid);
    gate_UnitHeader_c := c;
    gate_UnitHeader_at := t;
  |}).
  set (planned := map (GateA.plan_item p (absM m) (absP pi) (absC c) (num t))
    (map absSItem (alloc_vec_Vec_to_list sk.(gate_Skeleton_items)))).
  (* G2-G6: both sides ask the same questions in the same order. *)
  assert (Rust : forall k, enough_gate m pi (Some sk) <= k ->
    gate_gate_a inst k g n_max kid m pi c t (Some sk) =
      if ManifestAlg.wf_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) then
      if PolicyAlg.wf_policy (W2Types.gp_scheme p) (absP pi) then
      if PolicyAlg.fresh (absP pi) (num t) then
      if InputAlg.wf_unit (W2Types.gp_scheme p) (W2Types.gp_nmax p) (absSk sk) then
        v <- gate_decide inst k g kid m pi c t (alloc_vec_Vec_deref sk.(gate_Skeleton_items));
        Ok (Gate_ReleaseUnit_Released header v)
      else Ok (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidUnit)
      else Ok (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_StalePolicy)
      else Ok (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidPolicy)
      else Ok (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot)).
  { intros k Kk. unfold enough_gate, skeleton_size in Kk. unfold gate_gate_a. cbv zeta.
    rewrite (Snp7_holds G inst g _ _ m Agree D Texts) by lia. cbn [bind].
    rewrite (Gat1_holds _ pi D) by lia. cbn [bind].
    rewrite (Gat2_holds pi t). cbn [bind].
    rewrite (proj1 (Gat3_holds _ D)) by lia. rewrite Max. cbn [bind].
    replace (mkpolicy_Policy_t _ _ _ _ _ _ _ _ _) with pi by (destruct pi; reflexivity).
    reflexivity. }
  assert (Model : forall h o u, decoded p u (Some sk) ->
    (if ManifestAlg.wf_K (W2Types.gp_scheme p) (W2Types.gp_gbw p) (absM m) then
     if PolicyAlg.wf_policy (W2Types.gp_scheme p) (absP pi) then
     if PolicyAlg.fresh (absP pi) (num t) then
     if InputAlg.wf_unit (W2Types.gp_scheme p) (W2Types.gp_nmax p) (absSk sk) then
       W2Types.UnitOk (absHeader header) (map (GateA.release_item p (env m pi h o c t)
         (W2Types.pay u) (flat_map GateA.qr_row planned)) planned)
     else W2Types.UnitW W2Types.invalid_unit
     else W2Types.UnitW W2Types.stale_policy
     else W2Types.UnitW W2Types.invalid_policy
     else W2Types.UnitW W2Types.invalid_snapshot) = GateA.gate_a p (env m pi h o c t) u).
  { intros h o u Dec. unfold GateA.gate_a, GateA.preflight. rewrite Dec.
    cbn [option_map env W2Types.env_m W2Types.env_policy W2Types.env_c W2Types.env_t].
    rewrite (proj2 (Gat3_holds _ D) c). unfold absHeader. cbn [header gate_UnitHeader_uid
      gate_UnitHeader_kid gate_UnitHeader_ppid gate_UnitHeader_c gate_UnitHeader_at].
    rewrite Kid. destruct (ManifestAlg.wf_K _ _ _), (PolicyAlg.wf_policy _ _),
      (PolicyAlg.fresh _ _), (InputAlg.wf_unit _ _ _); reflexivity. }
  destruct (ManifestAlg.wf_K _ _ _) eqn:K; [|eexists; split; [|exact Rust]; exact Model].
  destruct (PolicyAlg.wf_policy _ _); [|eexists; split; [|exact Rust]; exact Model].
  destruct (PolicyAlg.fresh _ _); [|eexists; split; [|exact Rust]; exact Model].
  destruct (InputAlg.wf_unit _ _ _); [|eexists; split; [|exact Rust]; exact Model].
  (* G7-G9 *)
  apply ManifestRefl.L3_5 in K.
  destruct (Gat4_holds G inst g p kid m pi c t (alloc_vec_Vec_deref sk.(gate_Skeleton_items))
    Agree Kid K) as (v & V & Run).
  exists (Gate_ReleaseUnit_Released header v). split.
  - intros h o u Dec. rewrite <- (Model h o u Dec).
    exact (f_equal (W2Types.UnitOk (absHeader header)) (V _ _ _)).
  - intros k Kk. rewrite (Rust k Kk), Run; [reflexivity|].
    unfold enough_gate, skeleton_size, enough_admit, vlen in *.
    change (slice_to_list (alloc_vec_Vec_deref ?x)) with (alloc_vec_Vec_to_list x). lia.
Qed.

Theorem U2_holds : U2.
Proof.
  intros G inst g p n_max kid m pi c t sk h o u k r Premises Dec Kk R.
  destruct (U1_holds G inst g p n_max kid m pi c t sk Premises) as (r' & Model & Run).
  rewrite (Run k Kk) in R. injection R as <-. rewrite (Model h o u Dec). apply GateASound.T4.
Qed.

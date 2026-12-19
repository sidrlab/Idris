(* A1-r5 §§10–11, 13.2. T4c, completeness of the E0a gate. *)
From Stdlib Require Import List.
From Idris Require Import PolicyTypes W2Types InputSpec AdmissibleA
  ManifestRefl PolicyRefl InputRefl GateA GateASound.
Import ListNotations.

(* G2–G6. L5_4 includes the representation bounds on auth (DECISION §10.1). *)
Lemma preflight_complete : forall p m pi c t sk,
  AdmUnit p m pi c t sk -> preflight p m pi c t sk = None.
Proof.
  intros p m pi c t sk (K & P & F & C & S).
  apply L3_5 in K. apply L5_4 in P. apply L5_6 in F.
  apply L6_1 in C. apply L7_1 in S.
  unfold preflight. now rewrite K, P, F, C, S.
Qed.

(* G1–G9. The same output list carries all positions, including KT and KX. *)
Theorem T4c_unit : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h items,
    gate_a p e u = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk).
Proof.
  intros p e u sk DEC ADM. apply preflight_complete in ADM.
  unfold gate_a. rewrite DEC, ADM.
  eexists. eexists. split; [reflexivity|].
  split; [reflexivity|apply release_alignment].
Qed.

Corollary T4c_empty : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  sk_items sk = [] ->
  gate_a p e u =
    UnitOk (mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e)) [].
Proof.
  intros p e u sk DEC ADM EMPTY.
  destruct (T4c_unit p e u sk DEC ADM) as (h & items & OUT & -> & AL).
  rewrite EMPTY in AL. destruct items; [exact OUT|discriminate AL].
Qed.

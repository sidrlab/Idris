(* A1-r5 §13.1, T1′ (W4) for U = gate_a(𝒫; Env; u). Composition of T4
   (GateASound.v) with the derivation from Admissible_a (T1Admissible.v).
   Part (f) is stated up to t < q.vu; [t, q.vu) is W6 (STAB_a). *)
From Stdlib Require Import List.
From Idris Require Import Types W2Types ManifestSpec GateA GateASound T1Admissible.
Import ListNotations.

Theorem T1' : forall p env u h items i id k q,
  gate_a p env u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) ->
  k = KQ /\
  exists sk ev off len preq,
    gp_dec_sk p (sb u) = Some sk /\
    nth_error (sk_items sk) i = Some (SQ id ev off len preq) /\
    exists e, In e (entries (env_m env)) /\
      T1_a (env_m env) (env_policy env) (env_t env) ev e /\
      T1_b e off len q /\ T1_c e off len q /\
      T1_d p (env_m env) (env_policy env) (env_c env) (env_t env) sk h ev off len e q /\
      T1_e p (env_m env) off len e q /\
      T1_f p (env_m env) (env_policy env) (env_c env) (env_t env) e q /\
      T1_g (env_m env) (env_policy env) (env_t env) preq e len q.
Proof.
  intros p env u h items i id k q G N.
  exact (T1_admissible p env u (gate_a p env u) h items i id k q (T4 p env u) G N).
Qed.

(* (h): any two DQ obtained under one M, in one or different units. 𝒫, Π, c, t,
   H, O and u may differ; the page lists also need one Π and one t. *)
Theorem T1'_h : forall p1 p2 env1 env2 u1 u2 h1 h2 items1 items2 i1 i2
    id1 id2 k1 k2 q1 q2,
  gate_a p1 env1 u1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
  gate_a p2 env2 u2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
  env_m env1 = env_m env2 ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  q_txt q1 = q_txt q2 /\
  (env_policy env1 = env_policy env2 -> env_t env1 = env_t env2 ->
   forall f ps1 ids1 ps2 ids2,
     q_page q1 = Verified f ps1 ids1 -> q_page q2 = Verified f ps2 ids2 -> ps1 = ps2).
Proof.
  intros p1 p2 env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2 q1 q2
    G1 N1 G2 N2 EM ER EA EL.
  exact (T1_h_admissible p1 p2 env1 env2 u1 u2 _ _ h1 h2 items1 items2 i1 i2
    id1 id2 k1 k2 q1 q2 (T4 p1 env1 u1) G1 N1 (T4 p2 env2 u2) G2 N2 EM ER EA EL).
Qed.

(* Corollary (h′): q₁ under M₁, q₂ under M₂, K4 on any manifest whose entries
   are M₁.E ++ M₂.E. *)
Theorem T1'_h' : forall p1 p2 env1 env2 u1 u2 h1 h2 items1 items2 i1 i2
    id1 id2 k1 k2 q1 q2 mu,
  gate_a p1 env1 u1 = UnitOk h1 items1 ->
  nth_error items1 i1 = Some (mkItem id1 k1 (DQ q1)) ->
  gate_a p2 env2 u2 = UnitOk h2 items2 ->
  nth_error items2 i2 = Some (mkItem id2 k2 (DQ q2)) ->
  entries mu = entries (env_m env1) ++ entries (env_m env2) -> K4 mu ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  q_txt q1 = q_txt q2.
Proof.
  intros p1 p2 env1 env2 u1 u2 h1 h2 items1 items2 i1 i2 id1 id2 k1 k2 q1 q2 mu
    G1 N1 G2 N2 EU K ER EA EL.
  exact (T1_h'_admissible p1 p2 env1 env2 u1 u2 _ _ h1 h2 items1 items2 i1 i2
    id1 id2 k1 k2 q1 q2 mu (T4 p1 env1 u1) G1 N1 (T4 p2 env2 u2) G2 N2 EU K ER EA EL).
Qed.

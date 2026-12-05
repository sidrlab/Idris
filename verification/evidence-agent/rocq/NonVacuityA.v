(* A1-r5 §13.5: the parameters 𝒫₀, the statements NV_a(i)–(iv) and NV_sat,
   their witnesses and proofs. NV_a is universal over every 𝒫 of every scheme
   with ℓ_H ≥ 1 and N_max ≥ 2 that satisfies NV-GB and NV-DEC; (iii) also
   needs NV-FR (§2, «Область схемы E0a»). The witness 𝒫₀ of NV_sat is an
   instance, not a replacement for NV_a (PROOF_PLAN §6.3). *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec GateA
  NonVacuitySpec.
Import ListNotations.

(* ---------- 𝒫₀ (§13.5, NV_sat) ---------- *)

(* gbw₀(W, bs, be, j) := Some true, если W ≠ ⟨⟩ ∧ ((bs ∧ j = 0) ∨ (be ∧ j = |W|));
   иначе None. *)
Definition gbw0 : gbw_type := fun W bs be j =>
  if match W with [] => false | _ :: _ => true end &&
     ((bs && (j =? 0)) || (be && (j =? length W)))
  then Some true else None.
(* dec_sk₀(⟨k⟩) := Some sk_k при k ∈ {1,2,3,4}; dec_sk₀(b) := None иначе.
   ⟨k⟩ is the one-byte string. *)
Definition dec_sk0 (b : Bytes) : option Sk :=
  match map byte_nat b with
  | [1] => Some sk1 | [2] => Some sk2 | [3] => Some sk3 | [4] => Some sk4
  | _ => None
  end.
(* dec_tp₀(⟨0⟩) := Some tp₀; parseT₀(⟨0⟩) := Some gs₀; иначе None. *)
Definition dec_tp0 (b : Bytes) : option TP :=
  match map byte_nat b with [0] => Some tp0 | _ => None end.
Definition parseT0 (b : Bytes) : option (list Seg) :=
  match map byte_nat b with [0] => Some gs0 | _ => None end.
(* kid₀(M) := 0; sig_ok₀(k, b, s) := (k = 0), for every core type C. *)
Definition kid0 (_ : Manifest) : Digest := mkId 0.
Definition sig_ok0 {C : Type} (k : KeyId) (_ : C) (_ : Bytes) : bool :=
  id_nat k =? 0.
(* §13.5 fixes no scheme and no N_max for 𝒫₀. The smallest values of the
   NV_a domain are taken, ℓ_H = 1 and N_max = 2, so NV_a applies to 𝒫₀ and
   the refutations at ℓ_H = 0 and N_max = 1 (ExamplesW7) sit next to them. *)
Definition scheme0 : Scheme := mkScheme 1.
Definition P0 : GateParams :=
  mkGateParams scheme0 2 gbw0 dec_sk0 dec_tp0 parseT0 kid0.

(* ---------- Statements (§13.5) ---------- *)

(* «gate_a содержит DQ q»: the unit is released and one of its items has the
   decision DQ q. *)
Definition HasQuote (U : Unit) (q : QuoteOut) : Prop :=
  exists h items, U = UnitOk h items /\
    exists it, In it items /\ item_dec it = DQ q.

(* (i) Env and u with gate_a = UnitOk⟨h, ⟨⟨1, KQ, DQ q⟩, ⟨2, KT 1, DT τ⟩⟩⟩ and
   τ.st = Unreviewed. In E0a the conjunct holds by type (TStA has one
   constructor); it is kept as in §13.5. *)
Definition NV_a_i_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) h q tau,
    gate_a p E u = UnitOk h [mkItem (mkId 1) KQ (DQ q);
                             mkItem (mkId 2) (KT (mkId 1)) (DT tau)] /\
    tr_st tau = Unreviewed.
(* (ii) gate_a contains DQ q with q.page = Verified⟨_, ⟨g⟩, _⟩. *)
Definition NV_a_ii_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) q f g ids,
    HasQuote (gate_a p E u) q /\ q_page q = Verified f [g] ids.
(* (iii) gate_a contains DQ q from a fragment, q.aoff ≠ q.off, and for the
   entry e of the quote (e ∈ M.E, e.id = q.ev; unique by K1)
   gbw(win(e), sot(e), eot(e), |e.cl| + q.off) = None and e.base + q.off ∈ e.att.
   sot and eot enter the oracle as the booleans sotb and eotb, as in
   boundary_oracle (BoundarySpec). *)
Definition NV_a_iii_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) q,
    HasQuote (gate_a p E u) q /\ q_aoff q <> q_off q /\
    exists e, In e (entries (env_m E)) /\ eid e = q_ev q /\
      gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) = None /\
      In (base e + q_off q) (att e).
(* (iv) gate_a contains DQ q with q.page = Verified⟨_, ⟨g₁, g₂⟩, _⟩, g₁ ≠ g₂. *)
Definition NV_a_iv_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) q f g1 g2 ids,
    HasQuote (gate_a p E u) q /\ q_page q = Verified f [g1; g2] ids /\ g1 <> g2.

(* [Теорема NV_a] For every fixed scheme with ℓ_H ≥ 1 and every 𝒫 of it with
   NV-GB and NV-DEC, at N_max ≥ 2; (iii) with NV-FR in addition. The scheme
   and N_max are the fields gp_scheme and gp_nmax of 𝒫, ℓ_H is hash_bytes. *)
Definition NV_a_i : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_a_i_at p.
Definition NV_a_ii : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_a_ii_at p.
Definition NV_a_iii : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_FR p -> NV_a_iii_at p.
Definition NV_a_iv : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_a_iv_at p.

(* [Теорема NV_sat] ∃ 𝒫. NV-GB ∧ NV-FR ∧ NV-DEC ∧ NV-SIG, with NV-SIG for an
   arbitrary core type C (owner decision 2026-12-05): for every C there are
   p and sig_ok. *)
Definition NV_sat : Prop := forall C : Type,
  exists (p : GateParams) (sig_ok : KeyId -> C -> Bytes -> bool),
    NV_GB p /\ NV_FR p /\ NV_DEC p /\ NV_SIG sig_ok.

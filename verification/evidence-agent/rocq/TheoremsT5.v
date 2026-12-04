(* A1-r5 §13.3, T5 (W5) for U = gate_a(𝒫; Env; u). Composition of T4
   (GateASound.v) with T5_admissible (T5Admissible.v). (a) is a check of the
   definitions by review, not a theorem. (b) is in the scope of T1′ from W4;
   the full (b) follows W6 (DECISION §15). *)
From Stdlib Require Import List.
From Idris Require Import Types W2Types BoundaryAlg BoundaryRefl GateA GateASound
  ViewSpec T5View T5Admissible.

Theorem T5 : forall p env u h items,
  gate_a p env u = UnitOk h items ->
  T5_b p env u h items /\ T5_cde p env u items /\ T5_f h items.
Proof.
  intros p env u h items G.
  exact (T5_admissible p env u (gate_a p env u) h items (T4 p env u) G).
Qed.

(* The field inl of QB, decided in ViewSpec from the §4.3 predicate, agrees with
   the W1 decision procedure inline_safeb (inline_safeb_ref). *)
Lemma inl_of_inline_safeb : forall x, inl_of x = inline_safeb x.
Proof.
  intro x. destruct (inline_safeb x) eqn:B.
  - apply inl_of_spec, inline_safeb_ref. exact B.
  - destruct (inl_of x) eqn:I; [|reflexivity].
    apply inl_of_spec, inline_safeb_ref in I. rewrite I in B. discriminate B.
Qed.

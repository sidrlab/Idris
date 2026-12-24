(* W9. The registry over time: signed rows, S8 for the issuer and for the device, the pairs of a policy
   and a registry that an issuer can reach and publish. Formulas follow the sections on non-vacuity
   and on the duties of the issuer and the device of research/evidence-agent/E0B.md at the tag
   e0b-frozen (DECISION §63). S7 and Owned are in ReviewSpec.v.
   Specification layer: no GateA*, GateB*, *Alg, *Refl or Theorems*. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types CodecSpec NonVacuitySpec ReviewSpec CodecSpecB.
Import ListNotations.

(* body(x), what the signature of the row stands over. *)
Definition row_body (x : RegRow) : Body := match x with
  | RowR _ rp => BodyR (rep_core rp) | RowE _ e => BodyE (ev_core e) end.
(* The row x is added to the end of the registry. *)
Definition with_row (g : Registry) (x : RegRow) : Registry :=
  mkRegistry (reg_ppid g) (reg_editors g) (reg_rows g ++ [x]).
(* Every row has been admitted by t. *)
Definition By (t : Time) (g : Registry) : Prop := forall x, In x (reg_rows g) -> row_w x <= t.

Section Rows.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).

(* ---------- Signed rows ---------- *)
Definition SignedR (rp : Report) : Prop := let c := rep_core rp in
  Enc (fReport s) rp /\ repid rp = report_id s Hash n c /\
  rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true.
Definition SignedE (e : Event) : Prop := let c := ev_core e in
  Enc (fEvent s) e /\ rv_sig_ok p (ec_key c) (BodyE c) (ev_sig e) = true.
(* a is in Acc(cc,t): a signed Accept of the translation cc that acts at t. *)
Definition SignedAccept (cc : CC) (t : Time) (a : Report) : Prop := let c := rep_core a in
  SignedR a /\ rc_claim c = rv_claim p cc /\ Accepts (cc_tlang cc) a /\ rc_iss c <= t < rc_exp c.

(* ---------- S8 for the issuer ---------- *)
(* The row x may stand after the row y: the moments do not decrease, one body is admitted once. *)
Definition Follows (y x : RegRow) : Prop := row_w y <= row_w x /\ row_body y <> row_body x.
Definition Formed (w : Time) (rp : Report) : Prop := let c := rep_core rp in
  repid rp = report_id s Hash n c /\ (rc_verdict c = Accept -> rc_iss c <= w < rc_exp c).
(* The event e, admitted at w, names the report rp of the registry. The report that replaces it is
   another report of the registry on the same claim, and an Accept has not expired at w. *)
Definition Refers (g : Registry) (w : Time) (e : Event) (rp : Report) : Prop := let c := ev_core e in
  (exists w0, In (RowR w0 rp) (reg_rows g)) /\ repid rp = ec_target c /\
  forall new, ec_act c = Supersede new -> new <> ec_target c /\ exists w1 r1,
    In (RowR w1 r1) (reg_rows g) /\ repid r1 = new /\ rc_claim (rep_core r1) = rc_claim (rep_core rp) /\
    (rc_verdict (rep_core r1) = Accept -> w < rc_exp (rep_core r1)).
(* The issuer admits the row x to the registry g issued to pi. The authority is checked for the
   language that the report names. *)
Definition Joins (pi : Policy) (g : Registry) (x : RegRow) : Prop :=
  (forall y, In y (reg_rows g) -> Follows y x) /\
  match x with
  | RowR w rp => Formed w rp /\ TrustR p pi g w rp (rc_tlang (rep_core rp)) /\
      (rc_verdict (rep_core rp) = Accept -> ~ Disowned p pi g w rp)
  | RowE w e => exists rp, Refers g w e rp /\ TrustE p pi g w e rp (rc_tlang (rep_core rp)) end.

(* ---------- The pairs that an issuer reaches and publishes ---------- *)
(* A step admits a row to the registry issued to the policy, or changes the lists by S7. The other
   fields of the policy may change in any way. *)
Inductive Step : Policy -> Registry -> Policy -> Registry -> Prop :=
| a_row pi g x : reg_ppid g = policy_id pi -> Joins pi g x -> Step pi g pi (with_row g x)
| the_lists pi g pi' g' : reg_ppid g' = policy_id pi' -> Owned pi' g' ->
    reg_rows g' = reg_rows g -> S7 (reg_rows g) (auth pi) (auth pi') ->
    S7 (reg_rows g) (reg_editors g) (reg_editors g') -> Step pi g pi' g'.
Inductive Reachable (pi : Policy) (g : Registry) : Policy -> Registry -> Prop :=
| the_same : Reachable pi g pi g
| one_more pi1 g1 pi2 g2 :
    Reachable pi g pi1 g1 -> Step pi1 g1 pi2 g2 -> Reachable pi g pi2 g2.
Definition Published (pi : Policy) (g : Registry) : Prop := exists pi0 g0,
  reg_ppid g0 = policy_id pi0 /\ Owned pi0 g0 /\ reg_rows g0 = [] /\ Reachable pi0 g0 pi g.
(* The pairs of NV_b, published by the moment t. *)
Definition PublishedBy (t : Time) (pi : Policy) (g : Registry) : Prop :=
  Published pi g /\ By t g /\ Enc (fRegistry s) g.

(* ---------- S8 for the device ---------- *)
(* The conditions of Joins but two: the author is known instead of trusted at the moment w, and
   Disowned is left to gate_b. *)
Definition RowOk (pi : Policy) (g : Registry) (x : RegRow) : Prop := match x with
  | RowR w rp => Formed w rp /\ KnownR p pi rp (rc_tlang (rep_core rp))
  | RowE w e => exists rp, Refers g w e rp /\ KnownE p pi g e rp (rc_tlang (rep_core rp)) end.
(* Fits(now,Π,Γ), what the pair satisfies by itself; now is the time of the device with the allowed
   error. ForallOrdPairs takes every two rows in their order. *)
Definition PairFits (now : Time) (pi : Policy) (g : Registry) : Prop :=
  reg_ppid g = policy_id pi /\ Owned pi g /\ ForallOrdPairs Follows (reg_rows g) /\
  (forall x, In x (reg_rows g) -> RowOk pi g x) /\ By now g.
(* What the pair (pi',g') satisfies after (pi,g), the last pair that the device has taken. *)
Definition Continues (pi : Policy) (g : Registry) (pi' : Policy) (g' : Registry) : Prop :=
  (exists new, reg_rows g' = reg_rows g ++ new) /\ S7 (reg_rows g) (auth pi) (auth pi') /\
  S7 (reg_rows g) (reg_editors g) (reg_editors g').

(* ---------- A reviewer can sign an Accept of cc₀ ---------- *)
(* cc₀ is the claim of the translation that gate_a releases in NV_a (i). *)
Definition cc0 : CC := mkCC (mkId 10) 0 1 [1576] (mkId 2) gs0 (mkId 3) (mkId 4) None.
Definition NV_SIG_b : Prop := exists a, SignedAccept cc0 1 a.
End Rows.

(* Which rows an issuer accepts, which pairs of a policy and a registry it can publish, which of them a
   device takes and what NV_b of ../E0B.md says about them: addresses, signed rows, S8, the histories
   by S7 and S8. No gate is imported. They check the formulas of the specification and are not a
   result of W9. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec CodecSpec
  E0bReview E0bGate E0bCodec CheckAuthority.
Import ListNotations.

(* ---------- Addresses and the signed object ---------- *)
Section Address.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat).
Definition digestB (m : LabelB) (v : LabelTyB m) : nat := be_value (Hash (objB s n m v)).
Definition report_id (c : ReportCore) : ReportId := mkId (digestB LReport c).
Definition key_id (pk : Bytes) : KeyId := mkId (digestB LKey pk).
(* A signature stands over the object of the body. *)
Definition body_obj (b : Body) : Bytes := match b with
  | BodyR c => objB s n LReport c | BodyE c => objB s n LEvent c end.
Definition EncBody (b : Body) : Prop := match b with
  | BodyR c => Enc (fReportCore s) c | BodyE c => Enc (fEventCore s) c end.

(* ---------- Signed rows ---------- *)
Variable p : ReviewParams.
Definition SignedR (rp : Report) : Prop := let c := rep_core rp in
  Enc (fReport s) rp /\ repid rp = report_id c /\
  rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true.
Definition SignedE (e : Event) : Prop := let c := ev_core e in
  Enc (fEvent s) e /\ rv_sig_ok p (ec_key c) (BodyE c) (ev_sig e) = true.
(* Acc(cc,t). *)
Definition SignedAccept (cc : CC) (t : Time) (a : Report) : Prop := let c := rep_core a in
  SignedR a /\ rc_claim c = rv_claim p cc /\ Accepts (cc_tlang cc) a /\ rc_iss c <= t < rc_exp c.

(* ---------- S8 for the issuer: the row x joins the registry g issued to pi ---------- *)
Definition SameBody (y x : Row) : Prop := match y, x with
  | RowR _ a, RowR _ b => rep_core a = rep_core b
  | RowE _ a, RowE _ b => ev_core a = ev_core b
  | _, _ => False end.
(* The row x may stand after the row y. *)
Definition Follows (y x : Row) : Prop := row_w y <= row_w x /\ ~ SameBody y x.
(* What a row says by itself: the address and the dates of a report, the reports that an event names. *)
Definition Formed (w : Time) (rp : Report) : Prop := let c := rep_core rp in
  repid rp = report_id c /\ (rc_verdict c = Accept -> rc_iss c <= w < rc_exp c).
Definition Refers (g : Registry) (w : Time) (e : Event) (rp : Report) : Prop := let c := ev_core e in
  (exists w0, In (RowR w0 rp) (reg_rows g)) /\ repid rp = ec_target c /\
  forall new, ec_act c = Supersede new -> new <> ec_target c /\ exists w1 r1,
    In (RowR w1 r1) (reg_rows g) /\ repid r1 = new /\ rc_claim (rep_core r1) = rc_claim (rep_core rp) /\
    (rc_verdict (rep_core r1) = Accept -> w < rc_exp (rep_core r1)).
Definition Joins (pi : Policy) (g : Registry) (x : Row) : Prop :=
  (forall y, In y (reg_rows g) -> Follows y x) /\
  match x with
  | RowR w rp => Formed w rp /\ TrustR p pi g w rp (rc_tlang (rep_core rp)) /\
      (rc_verdict (rep_core rp) = Accept -> ~ Disowned p pi g w rp)
  | RowE w e => exists rp, Refers g w e rp /\ TrustE p pi g w e rp (rc_tlang (rep_core rp))
  end.
Definition with_row (g : Registry) (x : Row) : Registry :=
  mkRegistry (reg_ppid g) (reg_editors g) (reg_rows g ++ [x]).
(* A key belongs to one person in both lists. *)
Definition OneOwner (pi : Policy) (g : Registry) : Prop :=
  forall a b, In a (auth pi ++ reg_editors g) -> In b (auth pi ++ reg_editors g) ->
    auth_key a = auth_key b -> auth_reviewer a = auth_reviewer b.

(* ---------- The histories: rows by S8, lists by S7 ---------- *)
Inductive Step : Policy -> Registry -> Policy -> Registry -> Prop :=
| a_row pi g x : Joins pi g x -> Step pi g pi (with_row g x)
| the_lists pi g pi' g' : reg_ppid g' = policy_id pi' -> OneOwner pi' g' ->
    reg_rows g' = reg_rows g -> S7 (reg_rows g) (auth pi) (auth pi') ->
    S7 (reg_rows g) (reg_editors g) (reg_editors g') -> Step pi g pi' g'.
Inductive Later (pi : Policy) (g : Registry) : Policy -> Registry -> Prop :=
| the_same : Later pi g pi g
| one_more pi1 g1 pi2 g2 : Later pi g pi1 g1 -> Step pi1 g1 pi2 g2 -> Later pi g pi2 g2.
Definition Published (pi : Policy) (g : Registry) : Prop := exists pi0 g0,
  reg_ppid g0 = policy_id pi0 /\ OneOwner pi0 g0 /\ reg_rows g0 = [] /\ Later pi0 g0 pi g.
(* Every row has been admitted by t. *)
Definition By (t : Time) (g : Registry) : Prop := forall x, In x (reg_rows g) -> row_w x <= t.

(* ---------- S8 for the device ---------- *)
(* Of the conditions of Joins a device sees all but the trust at the moment w: the author is known. *)
Definition RowOk (pi : Policy) (g : Registry) (x : Row) : Prop := match x with
  | RowR w rp => Formed w rp /\ KnownR p pi rp (rc_tlang (rep_core rp))
  | RowE w e => exists rp, Refers g w e rp /\ KnownE p pi g e rp (rc_tlang (rep_core rp)) end.
(* What the pair must satisfy by itself; now is the time of the device with the allowed error. *)
Definition Fits (now : Time) (pi : Policy) (g : Registry) : Prop :=
  reg_ppid g = policy_id pi /\ OneOwner pi g /\ ForallOrdPairs Follows (reg_rows g) /\
  (forall x, In x (reg_rows g) -> RowOk pi g x) /\ By now g.
(* What the pair (pi', g') must satisfy after (pi, g), the last one that the device has taken. *)
Definition Continues (pi : Policy) (g : Registry) (pi' : Policy) (g' : Registry) : Prop :=
  (exists new, reg_rows g' = reg_rows g ++ new) /\ S7 (reg_rows g) (auth pi) (auth pi') /\
  S7 (reg_rows g) (reg_editors g) (reg_editors g').
End Address.

(* Π′ is Π with another pid and another list of authorities. *)
Definition reissue (pi : Policy) (id : PolicyId) (L : list AuthEntry) : Policy :=
  mkPolicy id (iss pi) (ttl pi) (rules pi) (rvb pi) (rvo pi) (rve pi) (rva pi) L.
Definition with_policy (e : Env) (pi : Policy) : Env :=
  mkEnv (env_m e) pi (env_h e) (env_o e) (env_c e) (env_t e).
(* The decision at the place i of a unit. *)
Definition at_b (U : UnitB) (i : nat) : option DecisionB := match U with
  | UnitOkB _ l => option_map ib_dec (nth_error l i) | UnitWB _ => None end.

(* W9. What the theorems of E0b on the release ask of a unit, or of a function in the place of gate_b:
   the consequences of T4_b, T4c_b, T4r_b with the row TS9b, DET, STAB_b, CONS, and the place of a
   translation for NV_b. Formulas follow the sections on the theorems and on non-vacuity of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63), the rows of T4r_b also
   research/evidence-agent/T4R.md (DECISION §54). The theorems put gate_a and gate_b here.
   Specification layer: no GateA*, GateB*, *Alg, *Refl or Theorems*. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types InputSpec AdmissibleA FirstFailureSpec
  ReviewSpec AdmissibleB.
Import ListNotations.

(* ---------- The translation at the place i ---------- *)
(* The unit has the translation tr at the place i, cc is its CC. The basis q of tr is the quote of
   the unit with the pid that tr refers to. *)
Definition Releases (U : Unit) (i : nat) (tr : TransOut) (cc : CC) : Prop :=
  exists h items x j q, U = UnitOk h items /\ nth_error items i = Some x /\ item_dec x = DT tr /\
    nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\ cc = cc_of q tr.
Definition ReleasesB (U : UnitB) (i : nat) (tr : TransOutB) (cc : CC) : Prop :=
  exists h items x j q, U = UnitOkB h items /\ nth_error items i = Some x /\ ib_dec x = DTb tr /\
    nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) /\ cc = cc_b q tr.
(* The decision at the place i. *)
Definition at_b (U : UnitB) (i : nat) : option DecisionB := match U with
  | UnitOkB _ items => option_map ib_dec (nth_error items i) | UnitWB _ => None end.
(* NV_b: the policy with another pid and another list of reviewers, and the same input with it. *)
Definition reissue (pi : Policy) (id : PolicyId) (L : list AuthEntry) : Policy :=
  mkPolicy id (iss pi) (ttl pi) (rules pi) (rvb pi) (rvo pi) (rve pi) (rva pi) L.
Definition with_policy (e : Env) (pi : Policy) : Env :=
  mkEnv (env_m e) pi (env_h e) (env_o e) (env_c e) (env_t e).

(* ---------- T4_b: the two consequences that the reviews add ---------- *)
(* No objection against a released translation is in force. *)
Definition Unopposed (pb : ReviewParams) (e : Env) (rv : option Registry) (U : UnitB) : Prop :=
  forall i tr cc, ReleasesB U i tr cc -> exists g, Has (env_policy e) rv g /\
    forall rp, ~ Neg pb (env_policy e) cc g rp.
(* HELD: rp, admitted at w, is an Accept behind a pair of V. Disowned is written out: each negative report
   of its author on the same claim is admitted before it and dated before it. *)
Definition Stands (pb : ReviewParams) (pi : Policy) (cc : CC) (t : Time) (g : Registry) (w : Time)
    (rp : Report) : Prop :=
  let d := rv_claim pb cc in let l := cc_tlang cc in
  Listed g d w rp /\ rc_verdict (rep_core rp) = Accept /\ rc_tlang (rep_core rp) = l /\
  TrustR pb pi g w rp l /\ t < rc_exp (rep_core rp) /\
  ~ (exists w' e, Named g w' e rp /\ KnownE pb pi g e rp l) /\
  forall w' o, Listed g d w' o -> rc_verdict (rep_core o) <> Accept -> Authentic pb pi o ->
    rc_reviewer (rep_core o) = rc_reviewer (rep_core rp) ->
    w' < w /\ rc_iss (rep_core o) < rc_iss (rep_core rp).
(* V has a pair, and its pairs are exactly those of the Accepts that stand. *)
Definition Held (pb : ReviewParams) (pi : Policy) (cc : CC) (t : Time) (g : Registry)
    (V : list (ProtoId * ReportId)) : Prop := V <> [] /\
  forall pr id, In (pr, id) V <-> exists w rp,
    rc_proto (rep_core rp) = pr /\ repid rp = id /\ Stands pb pi cc t g w rp.
(* The first sentence of the second consequence. The second one, on a report about another CC, has a
   premise on the collision of the claim and is stated in GateBSound. *)
Definition Attested (pb : ReviewParams) (e : Env) (rv : option Registry) (U : UnitB) : Prop :=
  forall i tr cc V, ReleasesB U i tr cc -> trb_st tr = Reviewed V ->
    exists g, Has (env_policy e) rv g /\ Held pb (env_policy e) cc (env_t e) g V.

(* ---------- T4c_b ---------- *)
Definition Complete (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) (U : UnitB) : Prop := forall sk, G_ok p e u sk ->
  exists h items, U = UnitOkB h items /\
    (forall i id ev off len pr, nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
      exists x, nth_error items i = Some x /\ forall q, ib_dec x = DQb q <->
        AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q) /\
    (forall i id qr, nth_error (sk_items sk) i = Some (ST id qr) ->
      exists x, nth_error items i = Some x /\ forall tr, ib_dec x = DTb tr <->
        AdmT_b p pb e rv (pay u) items i (ST id qr) tr).

(* ---------- T4r_b: the condition R of T4r with the reasons of Reason_b ---------- *)
(* The rows of E0a take the items of the unit of gate_b. AT1 is the only one that reads them, and it
   reads the quotes, so every other decision is put to one value. *)
Definition quotes_of (items : list ItemB) : list Item := map (fun i => mkItem (ib_pid i) (ib_kind i)
  match ib_dec i with DQb q => DQ q | _ => DW missing_basis end) items.
(* The row TS9b, w is what the rows TS1-TS8b have found. It passes with a status and fails with the
   reason why at Withheld why. *)
Definition TS9b (pb : ReviewParams) (e : Env) (rv : option Registry) (w : PrefixData) (s : Outcome)
    : Prop := match w with
  | TSegments _ q _ _ r gs => Status pb (env_policy e) rv (canonT q r gs) (env_t e) s
  | _ => False end.
(* The first failure of the chain of the element s. TS9b is the last row of the chain of ST and the only
   row with a reason of the reviews, so a reason of E0a is found by the chain of E0a, and a reason of
   the reviews after all of its rows have passed. *)
Definition First_b (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry)
    (payload : Payload) (items : list ItemB) (i : nat) (s : SItem) (why : ReasonB) : Prop :=
  match why with
  | Known_a w => First (ItemChain p e payload (quotes_of items) i s) w
  | By_review w => match s with
      | ST id qr => let C := TS p e payload (quotes_of items) i id qr in
          exists x, Prefix C (row_count C) x /\ TS9b pb e rv x (Withheld w)
      | _ => False end end.
Definition Reasons (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) (U : UnitB) : Prop :=
  (forall why, U = UnitWB why <-> exists w, why = Known_a w /\ First (FirstFailureSpec.G p e u) w) /\
  forall sk, G_ok p e u sk -> exists h items, U = UnitOkB h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e)) (env_c e) (env_t e) /\
    map (fun x => (ib_pid x, ib_kind x)) items = map (fun s => (pid s, kind s)) (sk_items sk) /\
    forall i s, nth_error (sk_items sk) i = Some s -> exists x, nth_error items i = Some x /\
      forall why, ib_dec x = DWb why <-> First_b p pb e rv (pay u) items i s why.

(* ---------- DET: what T4_b, T4c_b and T4r_b ask of a unit ---------- *)
Definition Meets (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) (U : UnitB) : Prop :=
  Admissible_b p pb e rv u U /\ Complete p pb e rv u U /\ Reasons p pb e rv u U.

(* ---------- STAB_b ---------- *)
Definition with_time (e : Env) (t : Time) : Env :=
  mkEnv (env_m e) (env_policy e) (env_h e) (env_o e) (env_c e) t.
(* The end of a decision that releases a quote or a translation. *)
Definition HasEnd (d : DecisionB) (vu : Time) : Prop :=
  (exists q, d = DQb q /\ vu = q_vu q) \/ (exists tr, d = DTb tr /\ vu = trb_vu tr).
Section Gate.
Variable gate : Env -> RawUnit -> UnitB.
(* At each t' of [t, vu) the unit is released with the header of that time and the element i is the
   same. *)
Definition Stays (e : Env) (u : RawUnit) (h : Header) (items : list ItemB) (i : nat) (vu : Time)
    : Prop := forall t', env_t e <= t' < vu -> exists h' items',
  gate (with_time e t') u = UnitOkB h' items' /\
  h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\ nth_error items' i = nth_error items i.
Definition Stable (e : Env) (u : RawUnit) : Prop := forall h items i x vu,
  gate e u = UnitOkB h items -> nth_error items i = Some x -> HasEnd (ib_dec x) vu ->
  Stays e u h items i vu.
End Gate.

(* ---------- CONS for the units Ua of gate_a and Ub of gate_b ---------- *)
(* The premise of (1): no report of the registry is on a translation of Ua. *)
Definition NoReports (pb : ReviewParams) (g : Registry) (Ua : Unit) : Prop :=
  forall i tr cc w rp, Releases Ua i tr cc -> In (RowR w rp) (reg_rows g) ->
    rc_claim (rep_core rp) <> rv_claim pb cc.
(* (3) An element with a translation Unreviewed is the element of gate_a, with its end. *)
Definition KeepsUnreviewed (Ua : Unit) (Ub : UnitB) : Prop := forall h itemsb i y tr,
  Ub = UnitOkB h itemsb -> nth_error itemsb i = Some y -> ib_dec y = DTb tr ->
  trb_st tr = Unreviewed_b ->
  exists items, Ua = UnitOk h items /\ nth_error (on_items iota_dec items) i = Some y.
(* (4) Only the decisions on translations change. *)
Definition OnlyTranslations (Ua : Unit) (Ub : UnitB) : Prop :=
  (forall why, Ub = UnitWB why <-> exists w, why = Known_a w /\ Ua = UnitW w) /\
  (forall h itemsb, Ub = UnitOkB h itemsb -> exists items, Ua = UnitOk h items /\
    length items = length itemsb /\
    forall i y, nth_error itemsb i = Some y -> exists x, nth_error items i = Some x /\
      ib_pid y = item_pid x /\ ib_kind y = item_kind x /\
      (forall q, ib_dec y = DQb q <-> item_dec x = DQ q) /\
      (forall w, ib_dec y = DWb (Known_a w) <-> item_dec x = DW w) /\
      (forall tr, ib_dec y = DTb tr -> exists ta, item_dec x = DT ta /\
         tr = with_status ta (trb_st tr) (trb_vu tr) /\ trb_vu tr <= tr_vu ta) /\
      (forall w, ib_dec y = DWb (By_review w) -> exists ta, item_dec x = DT ta)).

(* W9. The data and the predicates of the reviews of E0b: the CC of a translation, reports, events
   and the registry, authority, force, status, the order of FALL, the part of PART, S7. Formulas
   follow research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63).
   Specification layer: no GateA*, GateB*, *Alg, *Refl or Theorems*. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec GenericSpec.
Import ListNotations.

(* ---------- The CC of a translation ---------- *)
(* CC: what fixes the exact translation of the exact span. *)
Record CC := mkCC {
  cc_rev : RevId; cc_aoff : nat; cc_len : nat; cc_src : Text; cc_tlang : Lang;
  cc_segs : list Seg; cc_prov : ProvId; cc_mver : ModelVer; cc_gl : option Digest
}.
(* q is the basis of the translation, r its record, gs the parsed segments. *)
Definition canonT (q : QuoteOut) (r : PepRecord) (gs : list Seg) : CC :=
  mkCC (q_rev q) (q_aoff q) (q_len q) (q_txt q) (rec_tlang r) gs
    (rec_prov r) (rec_mver r) (rec_gl r).

(* ---------- Reports, events and the registry ---------- *)
Definition ReportId := Id ReportTag.
Inductive Verdict := Accept | Reject | Contested.
Record ReportCore := mkReportCore {
  rc_claim : Digest; rc_tlang : Lang; rc_reviewer : ReviewerId; rc_proto : ProtoId; rc_key : KeyId;
  rc_verdict : Verdict; rc_iss : Time; rc_exp : Time; rc_why : Digest
}.
Record Report := mkReport { repid : ReportId; rep_core : ReportCore; rep_sig : Bytes }.
Inductive Action := Withdraw | Supersede (new : ReportId).
Record EventCore := mkEventCore {
  ec_target : ReportId; ec_act : Action; ec_actor : ReviewerId; ec_key : KeyId;
  ec_iss : Time; ec_why : Digest
}.
Record Event := mkEvent { ev_core : EventCore; ev_sig : Bytes }.
Inductive RegRow := RowR (w : Time) (rp : Report) | RowE (w : Time) (e : Event).
Record Registry := mkRegistry {
  reg_ppid : PolicyId; reg_editors : list AuthEntry; reg_rows : list RegRow
}.
Inductive Body := BodyR (c : ReportCore) | BodyE (c : EventCore).
(* The two parameters that E0b adds to GateParams: the digest of a translation and the check of
   a signature. *)
Record ReviewParams := mkReviewParams {
  rv_claim : CC -> Digest; rv_sig_ok : KeyId -> Body -> Bytes -> bool
}.

(* The moment at which the issuer admitted the row, and the key that signs it. *)
Definition row_w (x : RegRow) : Time := match x with RowR w _ | RowE w _ => w end.
Definition row_key (x : RegRow) : KeyId :=
  match x with RowR _ rp => rc_key (rep_core rp) | RowE _ e => ec_key (ev_core e) end.

(* ---------- Authority ---------- *)
(* L is the list of reviewers, auth pi, or of editors, reg_editors g. grants is Grant(L,who,pr,k). *)
Definition Holds (who : ReviewerId) (pr : ProtoId) (k : KeyId) (a : AuthEntry) : Prop :=
  auth_reviewer a = who /\ auth_proto a = pr /\ auth_key a = k.
Definition holds_dec who pr k a : {Holds who pr k a} + {~ Holds who pr k a}.
Proof.
  unfold Holds. destruct (id_eq_dec (auth_reviewer a) who), (id_eq_dec (auth_proto a) pr),
    (id_eq_dec (auth_key a) k); (left; tauto) || (right; tauto).
Defined.
Definition grants (L : list AuthEntry) who pr k : list AuthEntry :=
  filter (fun a => if holds_dec who pr k a then true else false) L.
Definition Known (L : list AuthEntry) who pr k (l : Lang) : Prop :=
  exists a, In a (grants L who pr k) /\ m (auth_tl a) l.
(* The key is revoked in some entry of either list; the moment of the revocation has no part. *)
Definition RevK (pi : Policy) (g : Registry) (k : KeyId) : Prop :=
  exists a, In a (auth pi ++ reg_editors g) /\ auth_key a = k /\ auth_revoked a <> None.
Definition Trusted (pi : Policy) (g : Registry) (L : list AuthEntry) who pr k (l : Lang)
    (w : Time) : Prop :=
  exists a, grants L who pr k = [a] /\ m (auth_tl a) l /\
    auth_from a <= w < auth_until a /\ ~ RevK pi g k.

Section Force.
Variables (p : ReviewParams) (pi : Policy) (g : Registry).

Definition KnownR (rp : Report) (l : Lang) : Prop :=
  let c := rep_core rp in rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true /\
  Known (auth pi) (rc_reviewer c) (rc_proto c) (rc_key c) l.
Definition TrustR (w : Time) (rp : Report) (l : Lang) : Prop :=
  let c := rep_core rp in rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true /\
  Trusted pi g (auth pi) (rc_reviewer c) (rc_proto c) (rc_key c) l w.

(* The report is signed by a key of the reviewer that it names, for any protocol and language. *)
Definition Authentic (rp : Report) : Prop :=
  let c := rep_core rp in rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true /\
  exists a, In a (auth pi) /\ auth_reviewer a = rc_reviewer c /\ auth_key a = rc_key c.

(* The author of the report acts by the list of reviewers. By the list of editors acts anyone who is in
   it, the author too. *)
Definition Right (e : Event) (rp : Report) (L : list AuthEntry) : Prop :=
  (L = auth pi /\ ec_actor (ev_core e) = rc_reviewer (rep_core rp)) \/ L = reg_editors g.
Definition KnownE (e : Event) (rp : Report) (l : Lang) : Prop :=
  let c := ev_core e in rv_sig_ok p (ec_key c) (BodyE c) (ev_sig e) = true /\
  exists L, Right e rp L /\ Known L (ec_actor c) (rc_proto (rep_core rp)) (ec_key c) l.
Definition TrustE (w : Time) (e : Event) (rp : Report) (l : Lang) : Prop :=
  let c := ev_core e in rv_sig_ok p (ec_key c) (BodyE c) (ev_sig e) = true /\
  exists L, Right e rp L /\ Trusted pi g L (ec_actor c) (rc_proto (rep_core rp)) (ec_key c) l w.

(* ---------- Force ---------- *)
(* d is the claim of the translation, l its language. The current time has no part here. *)
Variables (d : Digest) (l : Lang).
Definition Listed (w : Time) (rp : Report) : Prop :=
  In (RowR w rp) (reg_rows g) /\ rc_claim (rep_core rp) = d.
Definition Named (w : Time) (e : Event) (rp : Report) : Prop :=
  In (RowE w e) (reg_rows g) /\ ec_target (ev_core e) = repid rp.
Definition Objection (w : Time) (rp : Report) : Prop :=
  Listed w rp /\ rc_verdict (rep_core rp) <> Accept /\ KnownR rp l.
(* The author of the Accept rp admitted at w has left it: the registry has a negative report of the same
   author on the same claim, and the Accept is not both admitted and dated after it. *)
Definition Disowned (w : Time) (rp : Report) : Prop := exists w' o,
  In (RowR w' o) (reg_rows g) /\ rc_claim (rep_core o) = rc_claim (rep_core rp) /\
  rc_reviewer (rep_core o) = rc_reviewer (rep_core rp) /\ rc_verdict (rep_core o) <> Accept /\
  Authentic o /\ (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
(* An Accept that names the language of the translation. *)
Definition Accepts (rp : Report) : Prop :=
  rc_verdict (rep_core rp) = Accept /\ rc_tlang (rep_core rp) = l.
Definition AccOn (rp : Report) : Prop := exists w,
  Listed w rp /\ Accepts rp /\ TrustR w rp l /\
  ~ (exists w' e, Named w' e rp /\ KnownE e rp l) /\ ~ Disowned w rp.
Definition Answered (rp : Report) : Prop :=
  exists w e, Named w e rp /\ TrustE w e rp l /\
    (ec_act (ev_core e) = Withdraw \/
     exists rp', ec_act (ev_core e) = Supersede (repid rp') /\ AccOn rp').
Definition NegOn (rp : Report) : Prop := (exists w, Objection w rp) /\ ~ Answered rp.
(* Opens of CLOSE and OPEN: an Accept or an event on an objection, both trusted. *)
Definition Opens (x : RegRow) : Prop := match x with
  | RowR w rp => rc_claim (rep_core rp) = d /\ Accepts rp /\ TrustR w rp l
  | RowE w e => exists w' rp, Objection w' rp /\ ec_target (ev_core e) = repid rp /\ TrustE w e rp l
  end.
End Force.

(* ---------- Status ---------- *)
Inductive TStB := Unreviewed_b | Reviewed (V : list (ProtoId * ReportId)).
(* A decision on the status is a reason to withhold or a status, so a status is never Withheld. *)
Inductive ReviewReason := review_unavailable | review_negative.
Inductive Outcome := Withheld (why : ReviewReason) | Admitted_as (st : TStB).
(* The order of pairs of A1-r5 §1.4. *)
Definition PairLt (x y : ProtoId * ReportId) : Prop :=
  id_nat (fst x) < id_nat (fst y) \/ (fst x = fst y /\ id_nat (snd x) < id_nat (snd y)).

Section Status.
Variables (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t : Time).

(* The registry is there and was issued to this policy. *)
Definition Has (g : Registry) : Prop := rv = Some g /\ reg_ppid g = policy_id pi.
Definition Neg (g : Registry) (rp : Report) : Prop :=
  NegOn p pi g (rv_claim p cc) (cc_tlang cc) rp.
(* The end exp has a part here and not in the force. *)
Definition ValidAcc (g : Registry) (rp : Report) : Prop :=
  AccOn p pi g (rv_claim p cc) (cc_tlang cc) rp /\ t < rc_exp (rep_core rp).
Definition VSet (g : Registry) (x : ProtoId * ReportId) : Prop :=
  exists rp, ValidAcc g rp /\ x = (rc_proto (rep_core rp), repid rp).
Definition Status (s : Outcome) : Prop := match s with
  | Withheld review_unavailable => ~ exists g, Has g
  | Withheld review_negative => exists g, Has g /\ exists rp, Neg g rp
  | Admitted_as Unreviewed_b =>
      exists g, Has g /\ ~ (exists rp, Neg g rp) /\ ~ exists rp, ValidAcc g rp
  | Admitted_as (Reviewed V) =>
      exists g, Has g /\ ~ (exists rp, Neg g rp) /\ V <> [] /\ CanonSet PairLt V (VSet g)
  end.
End Status.

(* The decision s' is not above s (FALL). *)
Definition Below (s' s : Outcome) : Prop := match s', s with
  | Withheld _, _ => True
  | Admitted_as Unreviewed_b, Admitted_as _ => True
  | Admitted_as (Reviewed V'), Admitted_as (Reviewed V) => incl V' V
  | Admitted_as _, _ => False end.

(* ---------- The part of a registry that is enough for the claim d (PART) ---------- *)
(* The reports on the claim and the events that name such a report. *)
Definition Concerns (g : Registry) (d : Digest) (x : RegRow) : Prop := match x with
  | RowR _ rp => rc_claim (rep_core rp) = d
  | RowE _ e => exists w rp, In (RowR w rp) (reg_rows g) /\ rc_claim (rep_core rp) = d /\
      ec_target (ev_core e) = repid rp end.
Definition Part (g g' : Registry) (d : Digest) : Prop :=
  reg_ppid g' = reg_ppid g /\ reg_editors g' = reg_editors g /\
  (forall x, In x (reg_rows g') -> In x (reg_rows g)) /\
  (forall x, In x (reg_rows g) -> Concerns g d x -> In x (reg_rows g')).

(* ---------- S7: the change of a list of authorities ---------- *)
(* rows are the rows admitted before the change, every new bound lies after them. *)
Definition After (rows : list RegRow) (t : Time) : Prop := forall x, In x rows -> row_w x < t.
(* An entry keeps all but the end, which only moves back, and gets at most one revocation. *)
Definition Kept (rows : list RegRow) (a b : AuthEntry) : Prop :=
  Holds (auth_reviewer a) (auth_proto a) (auth_key a) b /\
  auth_tl b = auth_tl a /\ auth_from b = auth_from a /\
  (auth_until b = auth_until a \/ (auth_until b < auth_until a /\ After rows (auth_until b))) /\
  (auth_revoked b = auth_revoked a \/ auth_revoked a = None).
(* L1 are the previous entries in their order, L2 the new ones. *)
Definition Extends (rows : list RegRow) (L L1 L2 : list AuthEntry) : Prop :=
  Forall2 (Kept rows) L L1 /\ forall b, In b L2 -> After rows (auth_from b).
(* The triple of a new entry is new in its list. *)
Definition auth_triple (a : AuthEntry) := (auth_reviewer a, auth_proto a, auth_key a).
Definition NewTriples (L1 L2 : list AuthEntry) : Prop := NoDup (map auth_triple L2) /\
  forall b, In b L2 -> grants L1 (auth_reviewer b) (auth_proto b) (auth_key b) = [].
(* S7(rows,L,L'). *)
Definition S7 (rows : list RegRow) (L L' : list AuthEntry) : Prop :=
  exists L1 L2, L' = L1 ++ L2 /\ Extends rows L L1 L2 /\ NewTriples L1 L2.
(* A key belongs to one person in both lists. *)
Definition Owned (pi : Policy) (g : Registry) : Prop :=
  forall a b, In a (auth pi ++ reg_editors g) -> In b (auth pi ++ reg_editors g) ->
    auth_key a = auth_key b -> auth_reviewer a = auth_reviewer b.

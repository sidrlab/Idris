(* W9. The computations of E0b on the reviews: the reports in force accs and negs, the status st_b and
   the end end_b. Formulas follow research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63).
   ReviewRefl proves that they decide the predicates of ReviewSpec and AdmissibleB. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types GenericSpec GenericAlg OrderInstances
  ManifestAlg PolicyAlg ReviewSpec.
Import ListNotations.

(* ---------- Authority ---------- *)
Definition knownb L who pr k l := existsb (fun a => mb (auth_tl a) l) (grants L who pr k).
Definition revkb pi g k := existsb (fun a => id_eqb (auth_key a) k &&
  match auth_revoked a with Some _ => true | None => false end) (auth pi ++ reg_editors g).
Definition trustedb pi g L who pr k l w := match grants L who pr k with
  | [a] => mb (auth_tl a) l && ((auth_from a <=? w) && (w <? auth_until a) && negb (revkb pi g k))
  | _ => false end.

(* ---------- Force ---------- *)
Section Force.
Variables (p : ReviewParams) (pi : Policy) (g : Registry) (d : Digest) (l : Lang).

Definition sigR rp := rv_sig_ok p (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp).
Definition sigE e := rv_sig_ok p (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e).
Definition by_list (f : list AuthEntry -> bool) (e : Event) (rp : Report) : bool :=
  (id_eqb (ec_actor (ev_core e)) (rc_reviewer (rep_core rp)) && f (auth pi)) || f (reg_editors g).
(* The row x is a known event that names the Accept rp. *)
Definition closesb (rp : Report) (x : RegRow) : bool := match x with
  | RowE _ e => id_eqb (ec_target (ev_core e)) (repid rp) && (sigE e && by_list (fun L =>
      knownb L (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) l) e rp)
  | _ => false end.
Definition acceptb (v : Verdict) := match v with Accept => true | _ => false end.
Definition about (rp : Report) := id_eqb (rc_claim (rep_core rp)) d.
(* rp is an objection to the claim d. *)
Definition objectsb (rp : Report) : bool := about rp &&
  (negb (acceptb (rc_verdict (rep_core rp))) && (sigR rp && knownb (auth pi)
     (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp)) (rc_key (rep_core rp)) l)).
Definition authenticb (rp : Report) : bool := sigR rp && existsb (fun a =>
  id_eqb (auth_reviewer a) (rc_reviewer (rep_core rp)) && id_eqb (auth_key a) (rc_key (rep_core rp))) (auth pi).
(* By the row x the author of the Accept rp admitted at w has left it. *)
Definition leavesb (w : Time) (rp : Report) (x : RegRow) : bool := match x with
  | RowR w' o => id_eqb (rc_claim (rep_core o)) (rc_claim (rep_core rp)) &&
      (id_eqb (rc_reviewer (rep_core o)) (rc_reviewer (rep_core rp)) &&
       (negb (acceptb (rc_verdict (rep_core o))) && (authenticb o &&
        ((w <=? w') || (rc_iss (rep_core rp) <=? rc_iss (rep_core o))))))
  | _ => false end.
Definition acceptsb (rp : Report) : bool :=
  acceptb (rc_verdict (rep_core rp)) && id_eqb (rc_tlang (rep_core rp)) l.
(* The Accept rp admitted at w is in force. *)
Definition holdsb (w : Time) (rp : Report) : bool := about rp &&
  (acceptsb rp && (sigR rp &&
     (trustedb pi g (auth pi) (rc_reviewer (rep_core rp)) (rc_proto (rep_core rp))
        (rc_key (rep_core rp)) l w &&
      (negb (existsb (closesb rp) (reg_rows g)) && negb (existsb (leavesb w rp) (reg_rows g)))))).
(* The reports of the rows that satisfy f. *)
Definition reports (f : Time -> Report -> bool) : list Report := flat_map (fun x => match x with
  | RowR w rp => if f w rp then [rp] else [] | _ => [] end) (reg_rows g).
Definition accs : list Report := reports holdsb.
(* The row x is a trusted event that answers the objection rp. *)
Definition answersb (rp : Report) (x : RegRow) : bool := match x with
  | RowE w e => id_eqb (ec_target (ev_core e)) (repid rp) && (sigE e && (by_list (fun L =>
      trustedb pi g L (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) l w) e rp &&
      match ec_act (ev_core e) with
      | Withdraw => true | Supersede n => existsb (fun a => id_eqb n (repid a)) accs end))
  | _ => false end.
Definition negs : list Report :=
  reports (fun _ rp => objectsb rp && negb (existsb (answersb rp) (reg_rows g))).
End Force.

(* ---------- Status ---------- *)
(* The order of the pairs of V. *)
Definition PairOrder : StrictOrder (ProtoId * ReportId) := LexOrder (IdOrder _) (IdOrder _).

Section StatusAt.
Variables (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t : Time).

Definition entry_of (rp : Report) : ProtoId * ReportId := (rc_proto (rep_core rp), repid rp).
Definition valid_pairs (g : Registry) : list (ProtoId * ReportId) :=
  map entry_of (filter (fun rp => t <? rc_exp (rep_core rp))
    (accs p pi g (rv_claim p cc) (cc_tlang cc))).
Definition st_b : Outcome := match rv with
  | None => Withheld review_unavailable
  | Some g => if id_eqb (reg_ppid g) (policy_id pi) then
      match negs p pi g (rv_claim p cc) (cc_tlang cc), sort_uniq PairOrder (valid_pairs g) with
      | _ :: _, _ => Withheld review_negative
      | [], [] => Admitted_as Unreviewed_b
      | [], V => Admitted_as (Reviewed V) end
    else Withheld review_unavailable
  end.
End StatusAt.

(* ---------- End ---------- *)
(* The ends of the Accepts in force. Those that have passed are here too, end_b drops them. *)
Definition acc_ends (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) : list Time :=
  match rv with
  | Some g => if id_eqb (reg_ppid g) (policy_id pi) then
      map (fun rp => rc_exp (rep_core rp)) (accs p pi g (rv_claim p cc) (cc_tlang cc)) else []
  | None => [] end.
(* The least of cap and of the ends that lie after t. *)
Definition end_b (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t cap : Time) : Time :=
  future_min t cap (acc_ends p pi rv cc).

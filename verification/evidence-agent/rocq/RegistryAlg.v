(* W9. The computations of S8: what the issuer checks before it adds a row and what the device checks
   before it takes a pair. Formulas follow the duties of the issuer and the device in
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63). RegistryRefl proves that they
   decide Joins, PairFits and Continues of RegistrySpec. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types ManifestAlg CodecSpec CodecAlg ReviewSpec
  CodecSpecB RegistrySpec ReviewAlg.
Import ListNotations.

(* ---------- Equality ---------- *)
Fixpoint list_eqb {A : Type} (eqb : A -> A -> bool) (x y : list A) : bool := match x, y with
  | [], [] => true | a :: x, b :: y => eqb a b && list_eqb eqb x y | _, _ => false end.
Definition verdict_eqb (x y : Verdict) : bool := match x, y with
  | Accept, Accept | Reject, Reject | Contested, Contested => true | _, _ => false end.
Definition action_eqb (x y : Action) : bool := match x, y with
  | Withdraw, Withdraw => true | Supersede a, Supersede b => id_eqb a b | _, _ => false end.
Definition core_eqb (x y : ReportCore) : bool :=
  id_eqb (rc_claim x) (rc_claim y) && id_eqb (rc_tlang x) (rc_tlang y) &&
  id_eqb (rc_reviewer x) (rc_reviewer y) && id_eqb (rc_proto x) (rc_proto y) &&
  id_eqb (rc_key x) (rc_key y) && verdict_eqb (rc_verdict x) (rc_verdict y) &&
  (rc_iss x =? rc_iss y) && (rc_exp x =? rc_exp y) && id_eqb (rc_why x) (rc_why y).
Definition event_eqb (x y : EventCore) : bool :=
  id_eqb (ec_target x) (ec_target y) && action_eqb (ec_act x) (ec_act y) &&
  id_eqb (ec_actor x) (ec_actor y) && id_eqb (ec_key x) (ec_key y) &&
  (ec_iss x =? ec_iss y) && id_eqb (ec_why x) (ec_why y).
Definition body_eqb (x y : Body) : bool := match x, y with
  | BodyR a, BodyR b => core_eqb a b | BodyE a, BodyE b => event_eqb a b | _, _ => false end.
Definition row_eqb (x y : RegRow) : bool := match x, y with
  | RowR w a, RowR v b => (w =? v) && id_eqb (repid a) (repid b) &&
      core_eqb (rep_core a) (rep_core b) && beqb (rep_sig a) (rep_sig b)
  | RowE w a, RowE v b => (w =? v) && event_eqb (ev_core a) (ev_core b) && beqb (ev_sig a) (ev_sig b)
  | _, _ => false end.
Definition pat_eqb (x y : Pat Lang) : bool := match x, y with
  | Any, Any => true | OneOf a, OneOf b => list_eqb id_eqb a b | _, _ => false end.

(* ---------- S8 for the issuer ---------- *)
Section Rows.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).

Definition followsb (y x : RegRow) : bool :=
  (row_w y <=? row_w x) && negb (body_eqb (row_body y) (row_body x)).
Definition trustRb pi g w rp l := sigR p rp && trustedb pi g (auth pi) (rc_reviewer (rep_core rp))
  (rc_proto (rep_core rp)) (rc_key (rep_core rp)) l w.
Definition trustEb pi g w e rp l := sigE p e && by_list pi g (fun L => trustedb pi g L
  (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) l w) e rp.
Definition formedb (w : Time) (rp : Report) : bool := let c := rep_core rp in
  id_eqb (repid rp) (report_id s Hash n c) &&
  (if acceptb (rc_verdict c) then (rc_iss c <=? w) && (w <? rc_exp c) else true).
(* The registry holds the report new, which may replace rp at w. *)
Definition newb (g : Registry) (w : Time) (rp : Report) (new : ReportId) : bool :=
  existsb (fun y => match y with
    | RowR _ r1 => id_eqb (repid r1) new && id_eqb (rc_claim (rep_core r1)) (rc_claim (rep_core rp)) &&
        (if acceptb (rc_verdict (rep_core r1)) then w <? rc_exp (rep_core r1) else true)
    | RowE _ _ => false end) (reg_rows g).
(* Refers for a report that the registry holds. *)
Definition refersb (g : Registry) (w : Time) (e : Event) (rp : Report) : bool := let c := ev_core e in
  id_eqb (repid rp) (ec_target c) && match ec_act c with
    | Withdraw => true | Supersede new => negb (id_eqb new (ec_target c)) && newb g w rp new end.
(* The event e names a report of the registry for which f holds. *)
Definition namesb (g : Registry) (w : Time) (e : Event) (f : Report -> bool) : bool :=
  existsb (fun y => match y with
    | RowR _ rp => refersb g w e rp && f rp | RowE _ _ => false end) (reg_rows g).
Definition joinsb (pi : Policy) (g : Registry) (x : RegRow) : bool :=
  forallb (fun y => followsb y x) (reg_rows g) &&
  match x with
  | RowR w rp => formedb w rp && trustRb pi g w rp (rc_tlang (rep_core rp)) &&
      (if acceptb (rc_verdict (rep_core rp)) then negb (existsb (leavesb p pi w rp) (reg_rows g)) else true)
  | RowE w e => namesb g w e (fun rp => trustEb pi g w e rp (rc_tlang (rep_core rp))) end.

(* ---------- S8 for the device, one pair ---------- *)
Definition row_okb (pi : Policy) (g : Registry) (x : RegRow) : bool := match x with
  | RowR w rp => formedb w rp && (sigR p rp && knownb (auth pi) (rc_reviewer (rep_core rp))
      (rc_proto (rep_core rp)) (rc_key (rep_core rp)) (rc_tlang (rep_core rp)))
  | RowE w e => namesb g w e (fun rp => sigE p e && by_list pi g (fun L => knownb L
      (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e))
      (rc_tlang (rep_core rp))) e rp) end.
Fixpoint orderedb (l : list RegRow) : bool := match l with
  | [] => true | y :: l => forallb (followsb y) l && orderedb l end.
(* No key belongs to two people. *)
Definition one_ownerb (L : list AuthEntry) : bool := pairb (fun a b =>
  if id_eqb (auth_key a) (auth_key b) then id_eqb (auth_reviewer a) (auth_reviewer b) else true) L.
Definition fitsb (now : Time) (pi : Policy) (g : Registry) : bool :=
  id_eqb (reg_ppid g) (policy_id pi) && (one_ownerb (auth pi ++ reg_editors g) &&
  (orderedb (reg_rows g) && (forallb (row_okb pi g) (reg_rows g) &&
   forallb (fun x => row_w x <=? now) (reg_rows g)))).
End Rows.

(* ---------- S7 and the pair after the last one taken ---------- *)
Definition afterb (rows : list RegRow) (t : Time) : bool := forallb (fun x => row_w x <? t) rows.
Definition keptb (rows : list RegRow) (a b : AuthEntry) : bool :=
  (id_eqb (auth_reviewer b) (auth_reviewer a) && (id_eqb (auth_proto b) (auth_proto a) &&
   id_eqb (auth_key b) (auth_key a))) &&
  (pat_eqb (auth_tl b) (auth_tl a) && ((auth_from b =? auth_from a) &&
  (((auth_until b =? auth_until a) || ((auth_until b <? auth_until a) && afterb rows (auth_until b))) &&
   match auth_revoked a, auth_revoked b with
   | None, _ => true | Some r, Some r' => r' =? r | Some _, None => false end))).
Fixpoint alignedb (rows : list RegRow) (L L1 : list AuthEntry) : bool := match L, L1 with
  | [], [] => true | a :: L, b :: L1 => keptb rows a b && alignedb rows L L1 | _, _ => false end.
(* The triples of L2 are different, and none of them is in L1. *)
Fixpoint newtriplesb (L1 L2 : list AuthEntry) : bool := match L2 with
  | [] => true
  | b :: L2 => match grants (L1 ++ L2) (auth_reviewer b) (auth_proto b) (auth_key b) with
      | [] => newtriplesb L1 L2 | _ => false end end.
Definition s7b (rows : list RegRow) (L L' : list AuthEntry) : bool :=
  let L1 := firstn (length L) L' in let L2 := skipn (length L) L' in
  alignedb rows L L1 && (forallb (fun b => afterb rows (auth_from b)) L2 && newtriplesb L1 L2).
Definition continuesb (pi : Policy) (g : Registry) (pi' : Policy) (g' : Registry) : bool :=
  list_eqb row_eqb (firstn (length (reg_rows g)) (reg_rows g')) (reg_rows g) &&
  (s7b (reg_rows g) (auth pi) (auth pi') && s7b (reg_rows g) (reg_editors g) (reg_editors g')).

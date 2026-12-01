(* Candidate A1-r5 §5: total finite evaluator and deadline calculation. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types TextSpec TextAlg ManifestAlg PolicyTypes PolicySpec.
Definition mb {tag} (p : Pat (Id tag)) (v : Id tag) : bool :=
  match p with Any => true | OneOf l => existsb (id_eqb v) l end.
Definition mob (p : Pat ProvId) (x : option ProvId) : bool :=
  match p, x with
  | Any, _ => true | OneOf l, Some v => existsb (id_eqb v) l
  | OneOf _, None => false end.
Definition op_eqb (x y : Op) : bool :=
  match x,y with
  | citation,citation | translation,translation | derived_display,derived_display
  | external_model,external_model | ocr,ocr | acquisition,acquisition
  | storage,storage | index,index | discovery,discovery | remote_view,remote_view
  | export,export | log,log | debug,debug | cache,cache
  | offline,offline | redistribution,redistribution => true
  | _,_ => false end.
Definition matchesb (r : Rule) (q : Req) : bool :=
  mb (rule_subj r) (rq_subj q) &&
  (mb (rule_obj r) (rq_obj q) && (op_eqb (rule_op r) (rq_op q) &&
  (mb (rule_ter r) (rq_ter q) && (mb (rule_pur r) (rq_pur q) &&
  mob (rule_prv r) (rq_prv q))))).
Definition activeb (r : Rule) (t : Time) := (rule_from r <=? t) && (t <? rule_until r).
Definition revokedb {tag} (xs : list (Id tag * Time)) (x : Id tag) (t : Time) :=
  existsb (fun kt => id_eqb x (fst kt) && (snd kt <=? t)) xs.
Definition revBb p := revokedb (rvb p).
Definition revOb p := revokedb (rvo p).
Definition revEb p := revokedb (rve p).
Definition revAb p := revokedb (rva p).
Definition allowb (r : Rule) := match eff r with AllowRule => true | DenyRule => false end.
Definition deny_matchb (r : Rule) (q : Req) :=
  negb (allowb r) && (matchesb r q && activeb r (rq_t q)).
Definition allow_matchb (r : Rule) (q : Req) :=
  allowb r && (matchesb r q && activeb r (rq_t q)).
Definition live_allowb (p : Policy) (r : Rule) (q : Req) :=
  allow_matchb r q && negb (revBb p (rule_basis r) (rq_t q)).
Definition revoked_allowb (p : Policy) (r : Rule) (q : Req) :=
  allow_matchb r q && revBb p (rule_basis r) (rq_t q).
Definition eval (p : Policy) (q : Req) : PolicyDecision :=
  if revOb p (rq_obj q) (rq_t q) then Deny Revoked
  else if existsb (fun r => deny_matchb r q) (rules p) then Deny RuleDenied
  else if existsb (fun r => live_allowb p r q) (rules p) then Allow
  else if existsb (fun r => revoked_allowb p r q) (rules p) then Deny Revoked
  else Unknown.
Definition fresh (p : Policy) (t : Time) := (iss p <=? t) && (t <? iss p + ttl p).
Definition times_for {tag} (x : Id tag) (xs : list (Id tag * Time)) : list Time :=
  map snd (filter (fun kt => id_eqb x (fst kt)) xs).
Definition rule_times (p : Policy) (q : Req) (r : Rule) : list Time :=
  if matchesb r q then rule_from r :: rule_until r :: times_for (rule_basis r) (rvb p)
  else nil.
Definition chg_times (p : Policy) (q : Req) : list Time :=
  flat_map (rule_times p q) (rules p) ++ times_for (rq_obj q) (rvo p).
Definition chgk_times (p : Policy) (ev : EvId) (as_ids : list AnchorId) : list Time :=
  times_for ev (rve p) ++ flat_map (fun a => times_for a (rva p)) as_ids.
Fixpoint future_min (t cap : Time) (xs : list Time) : Time :=
  match xs with
  | nil => cap
  | x :: rest => if t <? x then Nat.min x (future_min t cap rest)
                 else future_min t cap rest
  end.
Definition lease (p : Policy) (q : Req) :=
  future_min (rq_t q) (iss p + ttl p) (chg_times p q).
Definition leaseQ (p : Policy) (q : Req) (ev : EvId) (as_ids : list AnchorId) :=
  future_min (rq_t q) (lease p q) (chgk_times p ev as_ids).
Definition bounded_listb {A : Type} (f : A -> bool) (xs : list A) :=
  num_b (length xs) && forallb f xs.
Definition bounded_patb {tag} (f : nat -> bool) (p : Pat (Id tag)) :=
  match p with Any => true | OneOf l => bounded_listb (fun x => f (id_nat x)) l end.
Definition bounded_ruleb (s : Scheme) (r : Rule) :=
  num_b (id_nat (rid r)) && (bounded_patb num_b (rule_subj r) &&
  (bounded_patb (dig_b s) (rule_obj r) && (bounded_patb num_b (rule_ter r) &&
  (bounded_patb num_b (rule_pur r) && (bounded_patb num_b (rule_prv r) &&
  (num_b (id_nat (rule_basis r)) && (num_b (rule_from r) && num_b (rule_until r)))))))).
Definition bounded_authb (s : Scheme) (a : AuthEntry) :=
  num_b (id_nat (auth_reviewer a)) && (dig_b s (id_nat (auth_key a)) &&
  (dig_b s (id_nat (auth_proto a)) && (bounded_patb num_b (auth_tl a) &&
  (num_b (auth_from a) && (num_b (auth_until a) && opt_b num_b (auth_revoked a)))))).
Definition bounded_revlistb {tag} (f : nat -> bool) (xs : list (Id tag * Time)) :=
  bounded_listb (fun kt => f (id_nat (fst kt)) && num_b (snd kt)) xs.
Definition bounded_policyb (s : Scheme) (p : Policy) :=
  dig_b s (id_nat (policy_id p)) && (num_b (iss p) && (num_b (ttl p) &&
  (bounded_listb (bounded_ruleb s) (rules p) && (bounded_revlistb num_b (rvb p) &&
  (bounded_revlistb (dig_b s) (rvo p) && (bounded_revlistb (dig_b s) (rve p) &&
  (bounded_revlistb (dig_b s) (rva p) && bounded_listb (bounded_authb s) (auth p)))))))).
Definition wf_policy (s : Scheme) (p : Policy) :=
  nodupb id_eqb (map rid (rules p)) && ((1 <=? ttl p) &&
  (forallb (fun r => rule_from r <? rule_until r) (rules p) &&
  (bounded_policyb s p && num_b (iss p + ttl p)))).

(* Candidate A1-r5 §§2, 5.1–5.4: independent Prop semantics. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types TextSpec PolicyTypes.
Definition m {A : Type} (p : Pat A) (v : A) : Prop :=
  match p with Any => True | OneOf l => In v l end.
Definition mo (p : Pat ProvId) (x : option ProvId) : Prop :=
  match p, x with
  | Any, _ => True | OneOf l, Some v => In v l
  | OneOf _, None => False end.
Definition matches (r : Rule) (q : Req) : Prop :=
  m (rule_subj r) (rq_subj q) /\
  m (rule_obj r) (rq_obj q) /\ rule_op r = rq_op q /\
  m (rule_ter r) (rq_ter q) /\
  m (rule_pur r) (rq_pur q) /\ mo (rule_prv r) (rq_prv q).
Definition active (r : Rule) (t : Time) : Prop := rule_from r <= t < rule_until r.
Definition revoked_at {A : Type} (xs : list (A * Time)) (x : A) (t : Time) : Prop :=
  exists theta, In (x, theta) xs /\ theta <= t.
Definition RevB (p : Policy) b t := revoked_at (rvb p) b t.
Definition RevO (p : Policy) o t := revoked_at (rvo p) o t.
Definition RevE (p : Policy) e t := revoked_at (rve p) e t.
Definition RevA (p : Policy) a t := revoked_at (rva p) a t.
Definition LiveAllow (p : Policy) (r : Rule) (q : Req) : Prop :=
  In r (rules p) /\ eff r = AllowRule /\ matches r q /\ active r (rq_t q) /\
  ~ RevB p (rule_basis r) (rq_t q).
Definition LiveDeny (p : Policy) (r : Rule) (q : Req) : Prop :=
  In r (rules p) /\ eff r = DenyRule /\ matches r q /\ active r (rq_t q).
Definition RevokedAllow (p : Policy) (r : Rule) (q : Req) : Prop :=
  In r (rules p) /\ eff r = AllowRule /\ matches r q /\ active r (rq_t q) /\
  RevB p (rule_basis r) (rq_t q).
Definition Permitted (p : Policy) (q : Req) : Prop :=
  ~ RevO p (rq_obj q) (rq_t q) /\ (exists r, LiveAllow p r q) /\
  ~ (exists r, LiveDeny p r q).
Definition Fresh (p : Policy) (t : Time) : Prop := iss p <= t < iss p + ttl p.
Definition Chg (p : Policy) (q : Req) (b : Time) : Prop :=
  (exists r, In r (rules p) /\ matches r q /\
    (b = rule_from r \/ b = rule_until r)) \/
  (exists k, In (k,b) (rvb p) /\
    exists r, In r (rules p) /\ matches r q /\ rule_basis r = k) \/
  In (rq_obj q,b) (rvo p).
Definition ChgK (p : Policy) (ev : EvId) (P : AnchorId -> Prop) (b : Time) : Prop :=
  In (ev,b) (rve p) \/ exists a, In (a,b) (rva p) /\ P a.
Definition MinOK (t cap : Time) (P : Time -> Prop) (v : Time) : Prop :=
  v <= cap /\ (forall b, P b -> t < b -> v <= b) /\
  (v = cap \/ (P v /\ t < v)).
Definition LeaseOK (p : Policy) (q : Req) (v : Time) : Prop :=
  MinOK (rq_t q) (iss p + ttl p) (Chg p q) v.
Definition LeaseQOK (p : Policy) (q : Req) (ev : EvId)
    (P : AnchorId -> Prop) (v : Time) : Prop :=
  exists v0, LeaseOK p q v0 /\ MinOK (rq_t q) v0 (ChgK p ev P) v.
(* auth: representation bounds only, not semantic validity. *)
Definition bounded_list {A : Type} (P : A -> Prop) (xs : list A) :=
  bounded (length xs) /\ Forall P xs.
Definition bounded_pat {tag} (P : nat -> Prop) (p : Pat (Id tag)) : Prop :=
  match p with Any => True | OneOf l => bounded_list (fun x => P (id_nat x)) l end.
Definition bounded_rule (s : Scheme) (r : Rule) : Prop :=
  bounded (id_nat (rid r)) /\ bounded_pat bounded (rule_subj r) /\
  bounded_pat (bounded_digest s) (rule_obj r) /\ bounded_pat bounded (rule_ter r) /\
  bounded_pat bounded (rule_pur r) /\ bounded_pat bounded (rule_prv r) /\
  bounded (id_nat (rule_basis r)) /\ bounded (rule_from r) /\ bounded (rule_until r).
Definition bounded_auth (s : Scheme) (a : AuthEntry) : Prop :=
  bounded (id_nat (auth_reviewer a)) /\ bounded_digest s (id_nat (auth_key a)) /\
  bounded_digest s (id_nat (auth_proto a)) /\ bounded_pat bounded (auth_tl a) /\
  bounded (auth_from a) /\ bounded (auth_until a) /\
  match auth_revoked a with Some t => bounded t | None => True end.
Definition bounded_revlist {tag} (P : nat -> Prop) (xs : list (Id tag * Time)) :=
  bounded_list (fun kt => P (id_nat (fst kt)) /\ bounded (snd kt)) xs.
Definition bounded_policy (s : Scheme) (p : Policy) : Prop :=
  bounded_digest s (id_nat (policy_id p)) /\ bounded (iss p) /\ bounded (ttl p) /\
  bounded_list (bounded_rule s) (rules p) /\ bounded_revlist bounded (rvb p) /\
  bounded_revlist (bounded_digest s) (rvo p) /\
  bounded_revlist (bounded_digest s) (rve p) /\
  bounded_revlist (bounded_digest s) (rva p) /\ bounded_list (bounded_auth s) (auth p).
Definition WF_Policy (s : Scheme) (p : Policy) : Prop :=
  NoDup (map rid (rules p)) /\ 1 <= ttl p /\
  (forall r, In r (rules p) -> rule_from r < rule_until r) /\
  bounded_policy s p /\ bounded (iss p + ttl p).

(* A1-r5 §5.3a: complete independent outcome semantics; no evaluator imports. *)
Definition EvalResult (p : Policy) (q : Req) (d : PolicyDecision) : Prop :=
  match d with
  | Allow => Permitted p q
  | Deny RuleDenied =>
      ~ RevO p (rq_obj q) (rq_t q) /\ (exists r, LiveDeny p r q)
  | Deny Revoked =>
      RevO p (rq_obj q) (rq_t q) \/
      (~ RevO p (rq_obj q) (rq_t q) /\
       ~ (exists r, LiveDeny p r q) /\
       ~ (exists r, LiveAllow p r q) /\
       (exists r, RevokedAllow p r q))
  | Unknown =>
      ~ RevO p (rq_obj q) (rq_t q) /\
      ~ (exists r, LiveDeny p r q) /\
      ~ (exists r, LiveAllow p r q) /\
      ~ (exists r, RevokedAllow p r q)
  end.

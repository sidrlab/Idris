(* Independent W9 final review of 2c57a9399f7efe31c5942fab6e10fe96d2df7224, the repeated one: W9-R-04. Not a W9 module and
   not a regression: it compiles only against this revision, whose theorem on objections has the premise named here. *)
From Idris Require Import Types PolicyTypes W2Types ReviewSpec TheoremsForce IndependentW9Final2.
(* The premise is word for word that of TheoremsForce.objection_is_local. By candidate_premise_fails_here it is false
   on a pair of revisions that S8 publishes and that the text of LOC decides. *)
Theorem its_type p pi g g' d l rp : reg_editors g' = reg_editors g -> Candidate2Premise g g' d rp ->
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof. intros E [O X]. exact (objection_is_local p pi g g' d l E rp O X). Qed.
Theorem not_applicable : ~ (SameOn g_l g_l' S.rej_1 /\ forall w e a, Named g_l w e S.rej_1 ->
  ec_act (ev_core e) = Supersede (repid a) ->
  (exists w', List.In (RowR w' a) (reg_rows g_l) \/ List.In (RowR w' a) (reg_rows g_l')) ->
  SameOn g_l g_l' a /\ SameBy g_l g_l' d_l (rc_reviewer (rep_core a))).
Proof. exact candidate_premise_fails_here. Qed.
Print Assumptions its_type.
Print Assumptions not_applicable.

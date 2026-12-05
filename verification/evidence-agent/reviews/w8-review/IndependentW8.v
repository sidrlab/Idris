(* Independent final review of W8 (reviews/w8-review). Built on top of the
   candidate f73e2fcea145ef8653d58429d497235c21b729ef together with the modules
   that reviews/w8/reproduce.sh generates (ViewSpecW8M, ViewSpecW8R, GateAW8O)
   and the regression LinkW8; see reproduce-independent.sh. Nothing of the
   candidate is changed.

   W8-R-05 (probe 1): the (f2) and (f5) text mutants of the scenario are
   refuted by the candidate at the level of the list lemmas T5_f2_list and
   T5_f5_list (LinkW8). Here the same mutated views are refuted at the level of
   the goal theorem T5, i.e. on a concrete output of gate_a: the mutated T5(f2)
   and T5(f5) are false for gate_a itself.

   W8-R-02 (probes 2 and 3): the column «Чем охраняется» of AUDIT.md lists, for
   several W0–W2 lemmas, mutants that the lemma does not distinguish. Probe 2:
   L5.1 holds for the W1 remediation reason mutant (Deny RuleDenied → Deny
   Revoked), which only L5.8 (eval_result_ref) rejects. Probe 3: the statement
   of gate_a_total holds for every function, in particular for a GateA mutant
   of the scenario, so no GateA mutant guards it. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types PolicyAlg PolicySpec PolicyRefl GateA ViewSpec
  ExamplesA MutantCopiesW8.
From Idris Require T5View LinkW8 ViewSpecW8M ViewSpecW8R GateAW8O ExamplesW1Policy.
Import ListNotations.

(* ---------- Probe 1: (f2) and (f5) mutants at the level of gate_a ---------- *)

(* The exact output of ExamplesA: ⟨Q qid, T tid → qid, X xid⟩, all released but X. *)
Definition env_A := env manifest current [old_policy] [record0].
Definition u_A := mkRawUnit [] body.
Definition tr_A := trans0 test_provider 14.
Lemma gate_A : gate_a p0 env_A u_A = result ok_quote (DT tr_A).
Proof. exact assembled_exact_output. Qed.

(* (f2) mutant (refers_to negated): the TB of tid lands in the group of the X
   head, whose head is a WB, not the QB of tid's qref. *)
Lemma gate_level_f2_mutant_false :
  ~ (forall p e u h items, gate_a p e u = UnitOk h items ->
       T5View.T5_f2 items (LinkW8.conv_v_M (ViewSpecW8M.view (UnitOk h items)))).
Proof.
  intro S. pose proof (S p0 env_A u_A _ _ gate_A) as F.
  rewrite LinkW8.link_view_M in F. destruct F as (_ & _ & C).
  destruct (C (mkGroup (WB (Some xid) (Some (KX 99)) unsupported_type) [TB (TB_of tr_A)])
              (TB_of tr_A)) as (i & q & _ & _ & _ & _ & _ & H).
  - vm_compute. right. left. reflexivity.
  - left. reflexivity.
  - cbn in H. discriminate H.
Qed.

(* (f5) mutant (groups in reverse order): the heads are ⟨X, Q⟩ instead of ⟨Q, X⟩. *)
Lemma gate_level_f5_mutant_false :
  ~ (forall p e u h items, gate_a p e u = UnitOk h items ->
       T5View.T5_f5 items (LinkW8.conv_v_R (ViewSpecW8R.view (UnitOk h items)))).
Proof.
  intro S. pose proof (S p0 env_A u_A _ _ gate_A) as F.
  rewrite LinkW8.link_view_R in F. unfold T5View.T5_f5 in F. vm_compute in F. discriminate F.
Qed.

(* The pristine T5(f2), T5(f5) hold on the same output (TheoremsT5.T5), so the
   two refutations above are caused by the mutants alone. *)
Lemma gate_level_pristine_f2_f5 :
  T5View.T5_f2 (match result ok_quote (DT tr_A) with UnitOk _ l => l | _ => [] end)
    (view (result ok_quote (DT tr_A))) /\
  T5View.T5_f5 (match result ok_quote (DT tr_A) with UnitOk _ l => l | _ => [] end)
    (view (result ok_quote (DT tr_A))).
Proof.
  destruct (TheoremsT5.T5 _ _ _ _ _ gate_A) as (_ & _ & F).
  destruct F as (_ & _ & _ & F2 & _ & _ & F5 & _). split; assumption.
Qed.

(* ---------- Probe 2: L5.1 does not guard the reason mutant ---------- *)

(* The W1 remediation reason mutant (reviews/w1-remediation/reproduce.sh:24,
   s/then Deny RuleDenied/then Deny Revoked/ in PolicyAlg.eval), one line changed. *)
Definition eval_reason (p : Policy) (q : Req) : PolicyDecision :=
  if revOb p (rq_obj q) (rq_t q) then Deny Revoked
  else if existsb (fun r => deny_matchb r q) (rules p) then Deny Revoked
  else if existsb (fun r => live_allowb p r q) (rules p) then Allow
  else if existsb (fun r => revoked_allowb p r q) (rules p) then Deny Revoked
  else Unknown.

Lemma eval_reason_allow : forall p q, eval_reason p q = Allow <-> eval p q = Allow.
Proof.
  intros p q. unfold eval_reason, eval.
  destruct (revOb _ _ _); [split; discriminate|].
  destruct (existsb (fun r => deny_matchb r q) (rules p)); [split; discriminate|].
  destruct (existsb (fun r => live_allowb p r q) (rules p)); [tauto|].
  destruct (existsb (fun r => revoked_allowb p r q) (rules p)); split; discriminate.
Qed.

(* The statement of L5.1 is true for the mutant ... *)
Lemma L5_1_holds_for_reason_mutant : forall p q, eval_reason p q = Allow <-> Permitted p q.
Proof. intros p q. rewrite eval_reason_allow. apply L5_1. Qed.

(* ... while the statement of L5.8 is false for it. *)
Lemma L5_8_false_for_reason_mutant :
  ~ (forall p q d, eval_reason p q = d <-> EvalResult p q d).
Proof.
  intro S.
  pose (pi := ExamplesW1Policy.sample_policy
                [ExamplesW1Policy.allow_rule 1 1 10 30; ExamplesW1Policy.deny_rule 2 2 10 30]
                [(mkId 2, 10)] [] [] []).
  pose (q := ExamplesW1Policy.rq_example 11).
  assert (R : EvalResult pi q (Deny RuleDenied)).
  { apply eval_result_ref. exact ExamplesW1Policy.deny_overrides_revoked_basis. }
  apply S in R. vm_compute in R. discriminate R.
Qed.

(* ---------- Probe 3: gate_a_total does not distinguish any function ---------- *)

Lemma total_for_any_function :
  forall (f : GateParams -> Env -> RawUnit -> W2Types.Unit) p e u, exists! r, f p e u = r.
Proof. intros f p e u. exists (f p e u). split; [reflexivity|intros r R; exact R]. Qed.

(* The W6 GateA mutant «Q withheld by a response in O», generated by the scenario. *)
Lemma gate_a_total_for_mutant_O : forall p e u, exists! r, GateAW8O.gate_a p e u = r.
Proof. exact (total_for_any_function GateAW8O.gate_a). Qed.

Print Assumptions gate_A.
Print Assumptions gate_level_f2_mutant_false.
Print Assumptions gate_level_f5_mutant_false.
Print Assumptions gate_level_pristine_f2_f5.
Print Assumptions eval_reason_allow.
Print Assumptions L5_1_holds_for_reason_mutant.
Print Assumptions L5_8_false_for_reason_mutant.
Print Assumptions total_for_any_function.
Print Assumptions gate_a_total_for_mutant_O.

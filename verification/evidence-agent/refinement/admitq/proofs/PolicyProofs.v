(* SPDX-License-Identifier: MPL-2.0 *)
(* W14: proofs of the goals Pol of GoalsAdmitQ.v about policy_* of gen/.
   As in LookupProofs.v of W12, the argument about the loop that a mutant changes stands inside
   the theorem that must reject the mutant: revoked in Pol1, eval in Pol2, lease in Pol3. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestAlg PolicyTypes PolicyAlg PolicyRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs QuoteEndProofs ReprAdmitQ GoalsAdmitQ Loops.

(*** Pol1. revoked *)

(* The model tests both conditions at once, Rust one after the other. *)
Theorem Pol1_holds : Pol1.
Proof.
  assert (Loop : forall T tag inst (f : T -> Types.Id tag), eq_agrees inst f ->
    forall l x t k, S (length l) <= k -> policy_revoked_loop inst k l x t =
      Ok (PolicyAlg.revokedb (absRev f l) (f x) (num t))).
  { intros T tag inst f E l x t. induction l as [|[y since] l IH]; intros [|k] K;
      cbn [length] in K; [lia|reflexivity|lia|].
    change (policy_revoked_loop inst (S k) ((y, since) :: l) x t) with
      (b <- inst.(core_cmp_PartialEq_t_eq) y x;
       if b then if scalar_leb since t then Ok true else policy_revoked_loop inst k l x t
       else policy_revoked_loop inst k l x t).
    rewrite E, num_leb, IH by lia. cbn [bind].
    cbn [absRev map PolicyAlg.revokedb existsb fst snd]. rewrite (id_eqb_sym (f y)).
    destruct (ManifestAlg.id_eqb (f x) (f y)), (num since <=? num t); reflexivity. }
  repeat split; intros k l x t; apply Loop.
  - exact eq_BasisId.
  - exact eq_RevId.
  - exact eq_EvId.
  - exact eq_AnchorId.
Qed.

(*** Pol2. eval *)

Lemma pat_matches {T tag} inst (f : T -> Types.Id tag) : eq_agrees inst f ->
  forall p v k, S (pat_size p) <= k ->
    policy_Pat_matches inst k p v = Ok (PolicyAlg.mb (absPat f p) (f v)).
Proof.
  intros E [|l] v; [reflexivity|]. cbn [pat_size absPat PolicyAlg.mb]. unfold vlen.
  change (forall k, S (length (alloc_vec_Vec_to_list l)) <= k ->
    policy_Pat_matches_loop inst k (alloc_vec_Vec_to_list l) v =
      Ok (existsb (ManifestAlg.id_eqb (f v)) (map f (alloc_vec_Vec_to_list l)))).
  induction (alloc_vec_Vec_to_list l) as [|x m IH]; intros [|k] K;
    cbn [length] in K; [lia|reflexivity|lia|].
  change (policy_Pat_matches_loop inst (S k) (x :: m) v) with
    (b <- inst.(core_cmp_PartialEq_t_eq) x v;
     if b then Ok true else policy_Pat_matches_loop inst k m v).
  rewrite E, IH by lia. cbn [bind map existsb]. rewrite (id_eqb_sym (f x)).
  destruct (ManifestAlg.id_eqb (f v) (f x)); reflexivity.
Qed.

Lemma pat_matches_option {T} inst (f : T -> PolicyTypes.ProvId) : eq_agrees inst f ->
  forall p v k, S (pat_size p) <= k ->
    policy_Pat_matches_option inst k p v = Ok (PolicyAlg.mob (absPat f p) (option_map f v)).
Proof.
  intros E [|l] [v|] k K; try reflexivity. exact (pat_matches inst f E (Policy_Pat_OneOf l) v k K).
Qed.

Lemma op_code (o o' : idris_core_Op_t) :
  exists c c', idris_core_Op_code o = Ok c /\ idris_core_Op_code o' = Ok c' /\
    scalar_eqb c c' = PolicyAlg.op_eqb (absOp o) (absOp o').
Proof. destruct o, o'; do 2 eexists; repeat split. Qed.

Lemma rule_matches r rq k : S (rule_size r) <= k ->
  policy_Rule_matches k r rq = Ok (PolicyAlg.matchesb (absRule r) (absReq rq)).
Proof.
  unfold rule_size. intro K. unfold policy_Rule_matches.
  rewrite (pat_matches _ _ eq_SubjId), (pat_matches _ _ eq_RevId), (pat_matches _ _ eq_TerrId),
    (pat_matches _ _ eq_PurpId), (pat_matches_option _ _ eq_ProvId) by lia.
  destruct (op_code r.(policy_Rule_op) rq.(policy_Req_op)) as (c & c' & -> & -> & O).
  cbn [bind]. rewrite O.
  assert (And : forall a b : bool, (if a then Ok b else Ok false) = Ok (a && b))
    by (intros [] b; reflexivity).
  rewrite !And. reflexivity.
Qed.

Lemma rule_active r t :
  policy_Rule_active r t = Ok (PolicyAlg.activeb (absRule r) (num t)).
Proof.
  unfold policy_Rule_active, PolicyAlg.activeb. cbv zeta. rewrite num_leb, num_ltb.
  cbn [absRule PolicyTypes.rule_from PolicyTypes.rule_until].
  destruct (_ <=? _); reflexivity.
Qed.

(* The answer of the model when the object is not revoked, the rules l are left, and those
   before them gave no Deny in force. The flags: whether they gave an Allow in force on a
   standing basis, and on a revoked one. *)
Definition decision (p : PolicyTypes.Policy) (q : PolicyTypes.Req) (l : list PolicyTypes.Rule)
  (live withdrawn : bool) : PolicyTypes.PolicyDecision :=
  if existsb (fun r => PolicyAlg.deny_matchb r q) l then PolicyTypes.Deny PolicyTypes.RuleDenied
  else if live || existsb (fun r => PolicyAlg.live_allowb p r q) l then PolicyTypes.Allow
  else if withdrawn || existsb (fun r => PolicyAlg.revoked_allowb p r q) l
    then PolicyTypes.Deny PolicyTypes.Revoked
  else PolicyTypes.Unknown.

(* One rule, as Rust treats it. *)
Lemma decision_cons p q r l live withdrawn : decision p q (r :: l) live withdrawn =
  if PolicyAlg.matchesb r q && PolicyAlg.activeb r (PolicyTypes.rq_t q)
  then match PolicyTypes.eff r with
    | PolicyTypes.AllowRule =>
        if PolicyAlg.revBb p (PolicyTypes.rule_basis r) (PolicyTypes.rq_t q)
        then decision p q l live true else decision p q l true withdrawn
    | PolicyTypes.DenyRule => PolicyTypes.Deny PolicyTypes.RuleDenied
    end
  else decision p q l live withdrawn.
Proof.
  unfold decision, PolicyAlg.live_allowb, PolicyAlg.revoked_allowb, PolicyAlg.allow_matchb,
    PolicyAlg.deny_matchb, PolicyAlg.allowb. cbn [existsb].
  destruct (_ && PolicyAlg.activeb r _), (PolicyTypes.eff r), (PolicyAlg.revBb _ _ _),
    live, withdrawn; reflexivity.
Qed.

(* The lists that the loops of eval and lease go through for the rules l. *)
Definition rules_size (l : list policy_Rule_t) (rvb : alloc_vec_Vec (idris_core_BasisId_t *
  idris_core_Time_t)) : nat := S (length l + list_sum (map rule_size l) + vlen rvb).

Lemma rules_size_cons r l rvb k : rules_size (r :: l) rvb <= S k ->
  S (rule_size r) <= k /\ S (length (alloc_vec_Vec_to_list rvb)) <= k /\ rules_size l rvb <= k.
Proof.
  unfold rules_size, vlen. cbn [map length].
  change (list_sum (rule_size r :: map rule_size l)) with (rule_size r + list_sum (map rule_size l)).
  lia.
Qed.

Theorem Pol2_holds : Pol2.
Proof.
  destruct Pol1_holds as (RevB & RevO & _).
  intros pi [subj obj op ter pur prv t].
  set (rq := {| policy_Req_subj := subj; policy_Req_obj := obj; policy_Req_op := op;
    policy_Req_ter := ter; policy_Req_pur := pur; policy_Req_prv := prv; policy_Req_at := t |}).
  set (rvb := pi.(policy_Policy_rvb)).
  set (loop := fun k l => policy_eval_loop k l rvb subj obj op ter pur prv t).
  assert (Loop : forall l live withdrawn, exists d,
    absDecision d = decision (absP pi) (absReq rq) (map absRule l) live withdrawn /\
    forall k, rules_size l rvb <= k -> loop k l live withdrawn = Ok d).
  { induction l as [|r l IH]; intros live withdrawn.
    - exists (if live then Policy_PolicyDecision_Allow else if withdrawn
        then Policy_PolicyDecision_DenyRevoked else Policy_PolicyDecision_Unknown).
      split; [destruct live, withdrawn; reflexivity|].
      intros [|k] K; [inversion K|]. destruct live, withdrawn; reflexivity.
    - (* One iteration of Rust is one step of decision. *)
      assert (Step : forall k, rules_size (r :: l) rvb <= S k ->
        loop (S k) (r :: l) live withdrawn =
        if PolicyAlg.matchesb (absRule r) (absReq rq) && PolicyAlg.activeb (absRule r) (num t)
        then match r.(policy_Rule_eff) with
          | Policy_Effect_Allow =>
              if PolicyAlg.revBb (absP pi) (absNum r.(policy_Rule_basis)) (num t)
              then loop k l live true else loop k l true withdrawn
          | Policy_Effect_Deny => Ok Policy_PolicyDecision_DenyRule
          end
        else loop k l live withdrawn).
      { intros k K. apply rules_size_cons in K. destruct K as (R & B & _).
        change (loop (S k) (r :: l) live withdrawn) with
          (b <- policy_Rule_matches k r rq;
           if b then
             b1 <- policy_Rule_active r t;
             if b1 then
               match r.(policy_Rule_eff) with
               | Policy_Effect_Allow =>
                   b2 <- policy_revoked idris_core_BasisId_Insts_CoreCmpPartialEqBasisId k
                     (alloc_vec_Vec_deref rvb) r.(policy_Rule_basis) t;
                   if b2 then loop k l live true else loop k l true withdrawn
               | Policy_Effect_Deny => Ok Policy_PolicyDecision_DenyRule
               end
             else loop k l live withdrawn
           else loop k l live withdrawn).
        rewrite rule_matches, rule_active, RevB by assumption. cbn [bind].
        destruct (PolicyAlg.matchesb _ _), (PolicyAlg.activeb _ _); reflexivity. }
      assert (Next : forall live' withdrawn', exists d,
        absDecision d = decision (absP pi) (absReq rq) (map absRule l) live' withdrawn' /\
        forall k, rules_size (r :: l) rvb <= S k -> loop k l live' withdrawn' = Ok d).
      { intros live' withdrawn'. destruct (IH live' withdrawn') as (d & D & R).
        exists d. split; [exact D|]. intros k K. apply R, (rules_size_cons r), K. }
      assert (Bound : forall d, (forall k, rules_size (r :: l) rvb <= S k ->
        loop (S k) (r :: l) live withdrawn = Ok d) ->
        forall k, rules_size (r :: l) rvb <= k -> loop k (r :: l) live withdrawn = Ok d).
      { intros d H [|k] K; [inversion K|exact (H k K)]. }
      cbn [map]. rewrite decision_cons.
      change (PolicyTypes.rq_t (absReq rq)) with (num t).
      change (PolicyTypes.rule_basis (absRule r)) with (@absNum Types.BasisTag r.(policy_Rule_basis)).
      change (PolicyTypes.eff (absRule r)) with (absEffect r.(policy_Rule_eff)).
      revert Step.
      destruct (PolicyAlg.matchesb _ _ && PolicyAlg.activeb _ _);
        [destruct r.(policy_Rule_eff); cbn [absEffect]; [destruct (PolicyAlg.revBb _ _ _)|]|];
        intro Step.
      + destruct (Next live true) as (d & D & R). exists d. split; [exact D|].
        apply Bound. intros k K. rewrite (Step k K). exact (R k K).
      + destruct (Next true withdrawn) as (d & D & R). exists d. split; [exact D|].
        apply Bound. intros k K. rewrite (Step k K). exact (R k K).
      + exists Policy_PolicyDecision_DenyRule. split; [reflexivity|]. exact (Bound _ Step).
      + destruct (Next live withdrawn) as (d & D & R). exists d. split; [exact D|].
        apply Bound. intros k K. rewrite (Step k K). exact (R k K). }
  destruct (Loop (alloc_vec_Vec_to_list pi.(policy_Policy_rules)) false false) as (d & D & R).
  assert (Eval : forall k, S (policy_size pi) <= k -> policy_eval k pi rq =
    if PolicyAlg.revOb (absP pi) (absDigest obj) (num t)
    then Ok Policy_PolicyDecision_DenyRevoked else Ok d).
  { intros k K. unfold policy_size, vlen in K. unfold policy_eval. cbv zeta.
    rewrite RevO by (cbn [alloc_vec_Vec_deref slice_to_list proj1_sig]; lia).
    cbn [bind]. rewrite <- (R k) by (unfold rules_size, vlen, rvb; lia). reflexivity. }
  change (PolicyAlg.eval (absP pi) (absReq rq)) with
    (if PolicyAlg.revOb (absP pi) (absDigest obj) (num t)
     then PolicyTypes.Deny PolicyTypes.Revoked
     else decision (absP pi) (absReq rq)
       (map absRule (alloc_vec_Vec_to_list pi.(policy_Policy_rules))) false false).
  destruct (PolicyAlg.revOb _ _ _).
  - exists Policy_PolicyDecision_DenyRevoked. split; [reflexivity|exact Eval].
  - exists d. split; [exact D|exact Eval].
Qed.

(* Hence an answer of eval with any bound k is the answer of the model. *)

Lemma extends_revoked {T} (inst : core_cmp_PartialEq_t T T) l x t k k' : k <= k' ->
  extends (policy_revoked inst k l x t) (policy_revoked inst k' l x t).
Proof.
  change (k <= k' -> extends (policy_revoked_loop inst k (slice_to_list l) x t)
    (policy_revoked_loop inst k' (slice_to_list l) x t)).
  generalize (slice_to_list l) as m. revert k'.
  induction k as [|k IH]; intros [|k'] m K; try lia; cbn [policy_revoked_loop]; extends_body.
Qed.

Lemma extends_pat_matches {T} (inst : core_cmp_PartialEq_t T T) p v k k' : k <= k' ->
  extends (policy_Pat_matches inst k p v) (policy_Pat_matches inst k' p v).
Proof.
  destruct p as [|l]; [intros _; apply extends_refl|].
  change (k <= k' -> extends (policy_Pat_matches_loop inst k (alloc_vec_Vec_to_list l) v)
    (policy_Pat_matches_loop inst k' (alloc_vec_Vec_to_list l) v)).
  generalize (alloc_vec_Vec_to_list l) as m. revert k'.
  induction k as [|k IH]; intros [|k'] m K; try lia; cbn [policy_Pat_matches_loop]; extends_body.
Qed.

Lemma extends_pat_matches_option {T} (inst : core_cmp_PartialEq_t T T) p v k k' : k <= k' ->
  extends (policy_Pat_matches_option inst k p v) (policy_Pat_matches_option inst k' p v).
Proof.
  intro K. destruct p, v; cbn [policy_Pat_matches_option];
    first [apply extends_refl|apply extends_pat_matches, K].
Qed.

Global Hint Resolve extends_revoked extends_pat_matches extends_pat_matches_option : extends.

Lemma extends_rule_matches r rq k k' : k <= k' ->
  extends (policy_Rule_matches k r rq) (policy_Rule_matches k' r rq).
Proof. intro K. unfold policy_Rule_matches. extends_body. Qed.

Global Hint Resolve extends_rule_matches : extends.

Lemma extends_eval pi rq k k' : k <= k' ->
  extends (policy_eval k pi rq) (policy_eval k' pi rq).
Proof.
  assert (Loop : forall k k' l rvb subj obj op ter pur prv t live withdrawn, k <= k' ->
    extends (policy_eval_loop k l rvb subj obj op ter pur prv t live withdrawn)
      (policy_eval_loop k' l rvb subj obj op ter pur prv t live withdrawn)).
  { clear. induction k as [|k IH]; intros [|k'] l rvb subj obj op ter pur prv t live withdrawn K;
      try lia; cbn [policy_eval_loop]; extends_body. }
  intro K. unfold policy_eval. extends_body.
Qed.

Lemma eval_any_bound pi rq k d : policy_eval k pi rq = Ok d ->
  absDecision d = PolicyAlg.eval (absP pi) (absReq rq).
Proof.
  intro H. destruct (Pol2_holds pi rq) as (d' & D & R).
  apply (extends_eval pi rq k (k + S (policy_size pi)) ltac:(lia)) in H.
  rewrite R in H by lia. injection H as <-. exact D.
Qed.

(*** Pol3. lease_q *)

(* Rust keeps the least moment so far, the model takes the minimum from the end of the list. *)
Lemma future_min_cap t x c ys :
  PolicyAlg.future_min t (Nat.min x c) ys = Nat.min x (PolicyAlg.future_min t c ys).
Proof.
  induction ys as [|y ys IH]; [reflexivity|]. cbn [PolicyAlg.future_min]. rewrite IH.
  destruct (t <? y); [|reflexivity]. lia.
Qed.

Lemma future_min_app t c xs ys : PolicyAlg.future_min t c (xs ++ ys) =
  PolicyAlg.future_min t (PolicyAlg.future_min t c xs) ys.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [app PolicyAlg.future_min]. rewrite IH.
  destruct (t <? x); [|reflexivity]. symmetry. apply future_min_cap.
Qed.

(* With a moment after t among xs that neither cap precedes, the caps give the same. *)
Lemma future_min_caps t x c c' : t < x -> x <= c -> x <= c' -> forall xs, In x xs ->
  PolicyAlg.future_min t c xs = PolicyAlg.future_min t c' xs.
Proof.
  intros T C C' xs I. apply in_split in I. destruct I as (l & m & ->).
  assert (Head : forall b, x <= b -> PolicyAlg.future_min t b (x :: m ++ l) =
    PolicyAlg.future_min t x (m ++ l)).
  { intros b B. change (x :: m ++ l) with ([x] ++ m ++ l). rewrite future_min_app.
    cbn [PolicyAlg.future_min]. rewrite (proj2 (Nat.ltb_lt t x) T), Nat.min_l by exact B.
    reflexivity. }
  assert (Turn : forall b xs ys, PolicyAlg.future_min t b (xs ++ ys) =
    PolicyAlg.future_min t b (ys ++ xs)).
  { intros b xs ys. rewrite (future_min_app t b ys xs). induction xs as [|z zs IH]; [reflexivity|].
    cbn [app PolicyAlg.future_min]. rewrite IH. reflexivity. }
  rewrite !(Turn _ l). cbn [app]. rewrite !Head by assumption. reflexivity.
Qed.

Lemma sooner t cap x : exists v, policy_sooner t cap x = Ok v /\
  num v = PolicyAlg.future_min (num t) (num cap) [num x].
Proof.
  unfold policy_sooner. rewrite !num_ltb. cbn [PolicyAlg.future_min].
  destruct (num t <? num x); [|exists cap; split; reflexivity].
  destruct (Nat.ltb_spec (num x) (num cap)); eexists; (split; [reflexivity|lia]).
Qed.

Lemma next_revocation {T tag} inst (f : T -> Types.Id tag) : eq_agrees inst f ->
  forall (l : alloc_vec_Vec (T * idris_core_Time_t)) x t cap, exists v,
    num v = PolicyAlg.future_min (num t) (num cap)
      (PolicyAlg.times_for (f x) (absRev f (alloc_vec_Vec_to_list l))) /\
    forall k, S (vlen l) <= k ->
      policy_next_revocation inst k (alloc_vec_Vec_deref l) x t cap = Ok v.
Proof.
  intros E l x t. unfold vlen.
  change (forall cap, exists v,
    num v = PolicyAlg.future_min (num t) (num cap)
      (PolicyAlg.times_for (f x) (absRev f (alloc_vec_Vec_to_list l))) /\
    forall k, S (length (alloc_vec_Vec_to_list l)) <= k ->
      policy_next_revocation_loop inst k (alloc_vec_Vec_to_list l) x t cap = Ok v).
  induction (alloc_vec_Vec_to_list l) as [|[y since] m IH]; intro cap.
  - exists cap. split; [reflexivity|]. intros [|k] K; [inversion K|reflexivity].
  - assert (Step : forall k, policy_next_revocation_loop inst (S k) ((y, since) :: m) x t cap =
      if ManifestAlg.id_eqb (f x) (f y)
      then v <- policy_sooner t cap since; policy_next_revocation_loop inst k m x t v
      else policy_next_revocation_loop inst k m x t cap).
    { intro k. rewrite id_eqb_sym.
      change (policy_next_revocation_loop inst (S k) ((y, since) :: m) x t cap) with
        (b <- inst.(core_cmp_PartialEq_t_eq) y x;
         if b then v <- policy_sooner t cap since; policy_next_revocation_loop inst k m x t v
         else policy_next_revocation_loop inst k m x t cap).
      rewrite E. reflexivity. }
    unfold PolicyAlg.times_for. cbn [absRev map filter fst snd].
    revert Step. destruct (ManifestAlg.id_eqb (f x) (f y)); intro Step.
    + destruct (sooner t cap since) as (c & S' & C). destruct (IH c) as (v & V & R).
      exists v. split.
      * rewrite V, C, <- future_min_app. reflexivity.
      * intros [|k] K; [inversion K|]. rewrite Step, S'. apply R. cbn [length] in K. lia.
    + destruct (IH cap) as (v & V & R). exists v. split; [exact V|].
      intros [|k] K; [inversion K|]. rewrite Step. apply R. cbn [length] in K. lia.
Qed.

(* The least moment after t among those that both loops and the calls between them go through;
   the model goes through the same ones in the same order. What remains is the cap: Rust has
   2^64 - 1 where iss + delta does not fit. *)
Theorem Pol3_holds : Pol3.
Proof.
  intros pi rq ev used Premise. set (t := rq.(policy_Req_at)).
  set (rvb := pi.(policy_Policy_rvb)). set (rva := pi.(policy_Policy_rva)).
  assert (Rules : forall l cap, exists v,
    num v = PolicyAlg.future_min (num t) (num cap)
      (flat_map (PolicyAlg.rule_times (absP pi) (absReq rq)) (map absRule l)) /\
    forall k, rules_size l rvb <= k -> policy_lease_loop k l rvb rq cap = Ok (rq, v)).
  { induction l as [|r l IH]; intro cap.
    - exists cap. split; [reflexivity|]. intros [|k] K; [inversion K|reflexivity].
    - assert (Step : forall k, rules_size (r :: l) rvb <= S k ->
        policy_lease_loop (S k) (r :: l) rvb rq cap =
        if PolicyAlg.matchesb (absRule r) (absReq rq)
        then
          v2 <- policy_sooner t cap r.(policy_Rule_from);
          v3 <- policy_sooner t v2 r.(policy_Rule_until);
          v4 <- policy_next_revocation idris_core_BasisId_Insts_CoreCmpPartialEqBasisId k
            (alloc_vec_Vec_deref rvb) r.(policy_Rule_basis) t v3;
          policy_lease_loop k l rvb rq v4
        else policy_lease_loop k l rvb rq cap).
      { intros k K. apply rules_size_cons in K. destruct K as (R & _).
        change (policy_lease_loop (S k) (r :: l) rvb rq cap) with
          (b <- policy_Rule_matches k r rq;
           if b then
             v2 <- policy_sooner t cap r.(policy_Rule_from);
             v3 <- policy_sooner t v2 r.(policy_Rule_until);
             v4 <- policy_next_revocation idris_core_BasisId_Insts_CoreCmpPartialEqBasisId k
               (alloc_vec_Vec_deref rvb) r.(policy_Rule_basis) t v3;
             policy_lease_loop k l rvb rq v4
           else policy_lease_loop k l rvb rq cap).
        rewrite rule_matches by exact R. reflexivity. }
      cbn [map flat_map]. unfold PolicyAlg.rule_times at 1.
      revert Step. destruct (PolicyAlg.matchesb _ _); intro Step.
      + destruct (sooner t cap r.(policy_Rule_from)) as (v2 & S2 & V2).
        destruct (sooner t v2 r.(policy_Rule_until)) as (v3 & S3 & V3).
        destruct (next_revocation _ _ eq_BasisId rvb r.(policy_Rule_basis) t v3) as (v4 & V4 & R4).
        destruct (IH v4) as (v & V & R). exists v. split.
        * rewrite V, V4, V3, V2, <- !future_min_app. reflexivity.
        * intros [|k] K; [inversion K|]. rewrite Step, S2 by exact K. cbn [bind].
          rewrite S3. cbn [bind]. apply rules_size_cons in K. destruct K as (_ & B & K).
          rewrite R4 by exact B. exact (R k K).
      + destruct (IH cap) as (v & V & R). exists v. split; [exact V|].
        intros [|k] K; [inversion K|]. rewrite Step by exact K.
        apply R, (rules_size_cons r), K. }
  assert (Anchors : forall (l : list idris_core_AnchorId_t) cap, exists v,
    num v = PolicyAlg.future_min (num t) (num cap)
      (flat_map (fun a => PolicyAlg.times_for a (PolicyTypes.rva (absP pi))) (map absDigest l)) /\
    forall k, S (length l + vlen rva) <= k -> policy_lease_q_loop k l rva t cap = Ok v).
  { induction l as [|a l IH]; intro cap.
    - exists cap. split; [reflexivity|]. intros [|k] K; [inversion K|reflexivity].
    - destruct (next_revocation _ _ eq_AnchorId rva a t cap) as (v2 & V2 & R2).
      destruct (IH v2) as (v & V & R). exists v. split.
      + rewrite V, V2, <- future_min_app. reflexivity.
      + intros [|k] K; [inversion K|]. cbn [length] in K.
        change (policy_lease_q_loop (S k) (a :: l) rva t cap) with
          (v <- policy_next_revocation idris_core_AnchorId_Insts_CoreCmpPartialEqAnchorId k
             (alloc_vec_Vec_deref rva) a t cap;
           policy_lease_q_loop k l rva t v).
        rewrite R2 by lia. apply R. lia. }
  set (cap := match U64_checked_add pi.(policy_Policy_iss) pi.(policy_Policy_delta) with
    | Some v => v | None => core_num_U64_MAX end).
  assert (Cap : PolicyAlg.future_min (num t) (num cap) (PolicyAlg.chg_times (absP pi) (absReq rq)) =
    PolicyAlg.lease (absP pi) (absReq rq)).
  { unfold PolicyAlg.lease. change (PolicyTypes.rq_t (absReq rq)) with (num t).
    change (PolicyTypes.iss (absP pi) + PolicyTypes.ttl (absP pi)) with
      (num pi.(policy_Policy_iss) + num pi.(policy_Policy_delta)).
    pose proof (checked_add_spec pi.(policy_Policy_iss) pi.(policy_Policy_delta)) as Sum.
    subst cap. destruct (U64_checked_add _ _) as [e|].
    - f_equal. apply Nat2Z.inj. rewrite Nat2Z.inj_add, !num_Z. exact Sum.
    - (* The sum does not fit: by the premise some rule is in force, and its end is a u64. *)
      destruct Premise as [[k Allowed]|Fits]; [|unfold u64_max in Sum; lia].
      apply eval_any_bound in Allowed. symmetry in Allowed. apply PolicyRefl.L5_1 in Allowed.
      destruct Allowed as (_ & (r & I & _ & M & [_ Until] & _) & _).
      assert (U : (Z.of_nat (PolicyTypes.rule_until r) <= u64_max)%Z).
      { apply in_map_iff in I. destruct I as (r' & <- & _).
        cbn [absRule PolicyTypes.rule_until]. rewrite num_Z. exact (proj2 (to_Z_bounds _)). }
      apply (future_min_caps _ (PolicyTypes.rule_until r)).
      + exact Until.
      + apply Nat2Z.inj_le. rewrite num_Z. exact U.
      + apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, !num_Z. lia.
      + apply PolicyRefl.chg_times_ref. left. exists r. auto. }
  destruct (Rules (alloc_vec_Vec_to_list pi.(policy_Policy_rules)) cap) as (v1 & V1 & R1).
  destruct (next_revocation _ _ eq_RevId pi.(policy_Policy_rvo) rq.(policy_Req_obj) t v1)
    as (v2 & V2 & R2).
  destruct (next_revocation _ _ eq_EvId pi.(policy_Policy_rve) ev t v2) as (v3 & V3 & R3).
  destruct (Anchors (slice_to_list used) v3) as (v4 & V4 & R4).
  exists v4. split.
  - unfold PolicyAlg.leaseQ, PolicyAlg.chgk_times. rewrite future_min_app, <- Cap.
    unfold PolicyAlg.chg_times. rewrite future_min_app, V4, V3, V2, V1. reflexivity.
  - intros k K. unfold policy_size, vlen in K.
    change (policy_lease_q k pi rq ev used) with
      (v <- policy_lease k pi rq;
       v' <- policy_next_revocation idris_core_EvId_Insts_CoreCmpPartialEqEvId k
         (alloc_vec_Vec_deref pi.(policy_Policy_rve)) ev t v;
       policy_lease_q_loop k (slice_to_list used) rva t v').
    replace (policy_lease k pi rq) with (Ok v2).
    { cbn [bind]. rewrite R3 by (unfold vlen; lia). apply R4. unfold vlen, rva. lia. }
    unfold policy_lease. cbv zeta. fold cap.
    replace (match U64_checked_add pi.(policy_Policy_iss) pi.(policy_Policy_delta) with
      | None => Ok core_num_U64_MAX | Some e => Ok e end) with (Ok cap)
      by (subst cap; destruct (U64_checked_add _ _); reflexivity).
    cbn [bind].
    change (core_slice_Slice_iter (alloc_vec_Vec_deref pi.(policy_Policy_rules))) with
      (Ok (alloc_vec_Vec_to_list pi.(policy_Policy_rules))).
    cbn [bind]. fold rvb. rewrite R1 by (unfold rules_size, vlen, rvb; lia). cbn [bind].
    symmetry. apply R2. unfold vlen. lia.
Qed.

(* Hence a deadline returned with any bound k is that of the model. *)

Lemma extends_next_revocation {T} (inst : core_cmp_PartialEq_t T T) l x t cap k k' : k <= k' ->
  extends (policy_next_revocation inst k l x t cap) (policy_next_revocation inst k' l x t cap).
Proof.
  change (k <= k' -> extends (policy_next_revocation_loop inst k (slice_to_list l) x t cap)
    (policy_next_revocation_loop inst k' (slice_to_list l) x t cap)).
  generalize (slice_to_list l) as m. intro m. revert k' m cap.
  induction k as [|k IH]; intros [|k'] m cap K; try lia; cbn [policy_next_revocation_loop];
    extends_body.
Qed.

Global Hint Resolve extends_next_revocation : extends.

Lemma extends_lease pi rq k k' : k <= k' ->
  extends (policy_lease k pi rq) (policy_lease k' pi rq).
Proof.
  assert (Loop : forall k k' l rvb rq cap, k <= k' ->
    extends (policy_lease_loop k l rvb rq cap) (policy_lease_loop k' l rvb rq cap)).
  { clear. induction k as [|k IH]; intros [|k'] l rvb rq cap K; try lia; cbn [policy_lease_loop];
      extends_body. }
  intro K. unfold policy_lease. extends_body.
Qed.

Global Hint Resolve extends_lease : extends.

Lemma extends_lease_q pi rq ev used k k' : k <= k' ->
  extends (policy_lease_q k pi rq ev used) (policy_lease_q k' pi rq ev used).
Proof.
  assert (Loop : forall k k' l rva t cap, k <= k' ->
    extends (policy_lease_q_loop k l rva t cap) (policy_lease_q_loop k' l rva t cap)).
  { clear. induction k as [|k IH]; intros [|k'] l rva t cap K; try lia; cbn [policy_lease_q_loop];
      extends_body. }
  intro K. unfold policy_lease_q. extends_body.
Qed.

Global Hint Resolve extends_lease_q : extends.

(* Stated for the use in admit_q, after Allow; the other premise of Pol3 is not needed there. *)
Lemma lease_any_bound pi rq ev used k k' vu :
  policy_eval k' pi rq = Ok Policy_PolicyDecision_Allow -> policy_lease_q k pi rq ev used = Ok vu ->
  num vu = PolicyAlg.leaseQ (absP pi) (absReq rq) (absId ev) (map absDigest (slice_to_list used)).
Proof.
  intros Allowed H.
  destruct (Pol3_holds pi rq ev used (or_introl (ex_intro _ k' Allowed))) as (vu' & V & R).
  apply (extends_lease_q pi rq ev used k (k + S (policy_size pi + length (slice_to_list used)))
    ltac:(lia)) in H.
  rewrite R in H by lia. injection H as <-. exact V.
Qed.

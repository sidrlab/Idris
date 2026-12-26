(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: proofs of the goals R4 and R5 of GoalsAdmitQ.v, by the lemmas of ReprProofs.v of W12. *)
From Stdlib Require Import ZArith List Lia.
From Idris Require Types PolicyTypes W2Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs ReprAdmitQ GoalsAdmitQ.

(*** R4. The policy *)

Lemma absNum_inj {tag} (x y : u64) : @absNum tag x = @absNum tag y -> x = y.
Proof. intro H. exact (num_inj _ _ (f_equal Types.id_nat H)). Qed.

Lemma vec_map_inj {A B} (f : A -> B) : (forall x y, f x = f y -> x = y) ->
  forall v w : alloc_vec_Vec A,
    map f (alloc_vec_Vec_to_list v) = map f (alloc_vec_Vec_to_list w) -> v = w.
Proof. intros F v w H. apply content_inj. exact (map_inj _ F _ _ H). Qed.

Lemma absPat_inj {T A} (f : T -> A) : (forall x y, f x = f y -> x = y) ->
  forall p q, absPat f p = absPat f q -> p = q.
Proof.
  intros F [|v] [|w] H; try discriminate H; [reflexivity|].
  injection H as H. f_equal. exact (vec_map_inj _ F _ _ H).
Qed.

Lemma absRev_inj {T A} (f : T -> A) : (forall x y, f x = f y -> x = y) ->
  forall v w : alloc_vec_Vec (T * idris_core_Time_t),
    absRev f (alloc_vec_Vec_to_list v) = absRev f (alloc_vec_Vec_to_list w) -> v = w.
Proof.
  intros F. apply vec_map_inj. intros [x t] [y u] H. injection H as X T'.
  f_equal; [apply F, X|apply num_inj, T'].
Qed.

Lemma absOp_inj (o o' : idris_core_Op_t) : absOp o = absOp o' -> o = o'.
Proof. destruct o, o'; intro H; solve [reflexivity|discriminate H]. Qed.

(* Field by field, as in R1. *)
Lemma absRule_inj (r r' : policy_Rule_t) : absRule r = absRule r' -> r = r'.
Proof.
  destruct r as [rid eff subj obj ter pur op prv basis from until],
    r' as [rid' eff' subj' obj' ter' pur' op' prv' basis' from' until']. intro H. f_equal.
  - exact (absNum_inj _ _ (f_equal PolicyTypes.rid H)).
  - apply (f_equal PolicyTypes.eff) in H. destruct eff, eff'; solve [reflexivity|discriminate H].
  - exact (absPat_inj _ absNum_inj _ _ (f_equal PolicyTypes.rule_subj H)).
  - exact (absPat_inj _ absDigest_inj _ _ (f_equal PolicyTypes.rule_obj H)).
  - exact (absPat_inj _ absNum_inj _ _ (f_equal PolicyTypes.rule_ter H)).
  - exact (absPat_inj _ absNum_inj _ _ (f_equal PolicyTypes.rule_pur H)).
  - exact (absOp_inj _ _ (f_equal PolicyTypes.rule_op H)).
  - exact (absPat_inj _ absNum_inj _ _ (f_equal PolicyTypes.rule_prv H)).
  - exact (absNum_inj _ _ (f_equal PolicyTypes.rule_basis H)).
  - exact (num_inj _ _ (f_equal PolicyTypes.rule_from H)).
  - exact (num_inj _ _ (f_equal PolicyTypes.rule_until H)).
Qed.

Lemma absAuth_inj (a b : policy_AuthEntry_t) : absAuth a = absAuth b -> a = b.
Proof.
  destruct a as [reviewer key proto tl from until revoked],
    b as [reviewer' key' proto' tl' from' until' revoked']. intro H. f_equal.
  - exact (absNum_inj _ _ (f_equal PolicyTypes.auth_reviewer H)).
  - exact (absDigest_inj _ _ (f_equal PolicyTypes.auth_key H)).
  - exact (absDigest_inj _ _ (f_equal PolicyTypes.auth_proto H)).
  - exact (absPat_inj _ absNum_inj _ _ (f_equal PolicyTypes.auth_tl H)).
  - exact (num_inj _ _ (f_equal PolicyTypes.auth_from H)).
  - exact (num_inj _ _ (f_equal PolicyTypes.auth_until H)).
  - exact (option_map_inj _ num_inj _ _ (f_equal PolicyTypes.auth_revoked H)).
Qed.

Theorem R4_policy_holds : R4_policy.
Proof.
  intros [pid iss delta rules rvb rvo rve rva auth]
    [pid' iss' delta' rules' rvb' rvo' rve' rva' auth'] H. f_equal.
  - exact (absDigest_inj _ _ (f_equal PolicyTypes.policy_id H)).
  - exact (num_inj _ _ (f_equal PolicyTypes.iss H)).
  - exact (num_inj _ _ (f_equal PolicyTypes.ttl H)).
  - exact (vec_map_inj _ absRule_inj _ _ (f_equal PolicyTypes.rules H)).
  - exact (absRev_inj _ absNum_inj _ _ (f_equal PolicyTypes.rvb H)).
  - exact (absRev_inj _ absDigest_inj _ _ (f_equal PolicyTypes.rvo H)).
  - exact (absRev_inj _ absDigest_inj _ _ (f_equal PolicyTypes.rve H)).
  - exact (absRev_inj _ absDigest_inj _ _ (f_equal PolicyTypes.rva H)).
  - exact (vec_map_inj _ absAuth_inj _ _ (f_equal PolicyTypes.auth H)).
Qed.

(*** R4. The context, the request, the answer *)

Theorem R4_context_holds : R4_context.
Proof.
  intros [subj ter pur loc sel] [subj' ter' pur' loc' sel'] H. f_equal.
  - exact (absNum_inj _ _ (f_equal W2Types.c_subj H)).
  - exact (absNum_inj _ _ (f_equal W2Types.c_ter H)).
  - exact (absNum_inj _ _ (f_equal W2Types.c_pur H)).
  - exact (absNum_inj _ _ (f_equal W2Types.c_loc H)).
  - exact (option_map_inj _ absDigest_inj _ _ (f_equal W2Types.c_sel H)).
Qed.

Lemma absPreq_inj (p q : admit_PageRequest_t) : absPreq p = absPreq q -> p = q.
Proof.
  destruct p as [fac fallback], q as [fac' fallback']. intro H. f_equal.
  - exact (absDigest_inj _ _ (f_equal W2Types.requested_fac H)).
  - exact (f_equal W2Types.fallback H).
Qed.

Theorem R4_item_holds : R4_item.
Proof.
  intros [pid ev off len preq] [pid' ev' off' len' preq'] H.
  injection H as Pid Ev Off Len Preq. f_equal.
  - exact (num_inj _ _ Pid).
  - exact (absDigest_inj (tag := Types.EvTag) _ _ (f_equal Types.mkId Ev)).
  - exact (num_inj _ _ Off).
  - exact (num_inj _ _ Len).
  - exact (option_map_inj _ absPreq_inj _ _ Preq).
Qed.

Lemma absPage_inj (p q : admit_PageState_t) : absPage p = absPage q -> p = q.
Proof.
  destruct p as [|f pages anchors|f], q as [|f' pages' anchors'|f']; intro H;
    try discriminate H; [reflexivity|..].
  - injection H as F P A. f_equal.
    + exact (absDigest_inj (tag := Types.FacTag) _ _ (f_equal Types.mkId F)).
    + exact (vec_map_inj _ absNum_inj _ _ P).
    + exact (vec_map_inj _ absDigest_inj _ _ A).
  - injection H as F. f_equal.
    exact (absDigest_inj (tag := Types.FacTag) _ _ (f_equal Types.mkId F)).
Qed.

Theorem R4_quote_holds : R4_quote.
Proof.
  intros [pid txt ev off len rev obj orig aoff kid ppid page vu]
    [pid' txt' ev' off' len' rev' obj' orig' aoff' kid' ppid' page' vu'] H. f_equal.
  - exact (absNum_inj _ _ (f_equal W2Types.q_pid H)).
  - exact (absText_inj _ _ (f_equal W2Types.q_txt H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.q_ev H)).
  - exact (num_inj _ _ (f_equal W2Types.q_off H)).
  - exact (num_inj _ _ (f_equal W2Types.q_len H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.q_rev H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.q_obj H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.q_orig H)).
  - exact (num_inj _ _ (f_equal W2Types.q_aoff H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.q_kid H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.q_ppid H)).
  - exact (absPage_inj _ _ (f_equal W2Types.q_page H)).
  - exact (num_inj _ _ (f_equal W2Types.q_vu H)).
Qed.

Theorem R4_refusal_holds : R4_refusal.
Proof. intros w w'. destruct w, w'; intro H; solve [reflexivity|discriminate H]. Qed.

Theorem R4_answer_holds : R4_answer.
Proof.
  intros [q|w] [q'|w'] H; try discriminate H; cbn [absD] in H; f_equal.
  - apply R4_quote_holds. congruence.
  - apply R4_refusal_holds. congruence.
Qed.

(*** R5 *)

(* The number that the bytes l write after the prefix a. *)
Abbreviation number l a := (fold_left (fun acc x => 256 * acc + to_Z x)%Z l a).

Lemma number_ge : forall (l : list u8) a, (0 <= a)%Z ->
  (a * 256 ^ Z.of_nat (length l) <= number l a)%Z.
Proof.
  induction l as [|x l IH]; intros a A; [cbn; lia|].
  cbn [fold_left length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by apply Nat2Z.is_nonneg.
  pose proof (to_Z_bounds x) as X. specialize (IH (256 * a + to_Z x)%Z ltac:(lia)).
  pose proof (Z.pow_nonneg 256 (Z.of_nat (length l)) ltac:(discriminate)). nia.
Qed.

(* A smaller prefix gives a smaller number, whatever the equally many bytes after it are. *)
Lemma number_lt (l m : list u8) a b : length l = length m -> (0 <= a < b)%Z ->
  (number l a < number m b)%Z.
Proof.
  intros L [A B]. pose proof (be_Z_bound l a) as U. pose proof (number_ge m b ltac:(lia)) as D.
  rewrite L in U. pose proof (Z.pow_nonneg 256 (Z.of_nat (length m)) ltac:(discriminate)). nia.
Qed.

(* The first different byte decides both the order of the arrays and that of the numbers. *)
Theorem R5_cmp_holds : R5_cmp.
Proof.
  assert (Lists : forall (l m : list u8) a, length l = length m -> (0 <= a)%Z ->
    exists o, list_cmp core_cmp_OrdU8.(core_cmp_Ord_t_cmp) l m = Ok o /\
      absOrdering o = Z.compare (number l a) (number m a)).
  { induction l as [|x l IH]; intros [|y m] a L A; try discriminate L.
    - exists Core_cmp_Ordering_Equal. split; [reflexivity|]. symmetry. apply Z.compare_refl.
    - injection L as L. cbn [list_cmp core_cmp_OrdU8 core_cmp_Ord_t_cmp fold_left].
      unfold U8_Insts_CoreCmpOrd_cmp, u8_cmp, scalar_ltb, scalar_eqb.
      pose proof (to_Z_bounds x) as X. pose proof (to_Z_bounds y) as Y.
      destruct (Z.ltb_spec (to_Z x) (to_Z y)) as [Lt|Ge];
        [|destruct (Z.eqb_spec (to_Z x) (to_Z y)) as [E|N]]; cbn [bind].
      + eexists. split; [reflexivity|]. symmetry. apply Z.compare_lt_iff, number_lt; [exact L|lia].
      + rewrite E. apply IH; [exact L|lia].
      + eexists. split; [reflexivity|]. symmetry. apply Z.compare_gt_iff, number_lt; [auto|lia]. }
  intros d d'. destruct (Lists (array_to_list d) (array_to_list d') 0%Z) as (o & R & O).
  { apply Nat2Z.inj. rewrite !array_length. reflexivity. }
  { reflexivity. }
  exists o. split; [exact R|]. rewrite O. symmetry.
  apply Z2Nat.inj_compare; apply be_Z_nonneg; reflexivity.
Qed.

Theorem R5_op_holds : R5_op.
Proof.
  intros o o'. destruct o, o'; do 2 eexists; (split; [reflexivity|split; [reflexivity|]]);
    vm_compute; split; intro H; solve [reflexivity|discriminate H].
Qed.

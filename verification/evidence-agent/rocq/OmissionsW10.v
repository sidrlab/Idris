(* F-001. Postprocess only the result. All inputs, including payload and
   historical policy, are identical to those of W7(i) and W7(iii).
   The scenario checks the types of refute_* against the mutated statements. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec AdmissibleA GateA
  HiQSpec ViewSpec ExamplesA NonVacuitySpec NonVacuityA ExamplesW7 ExamplesW10.
Import ListNotations.

Definition omit_unit (why : Reason) (out : Unit) : Unit :=
  match out with UnitOk _ _ => UnitW why | _ => out end.
Definition omit_Q (why : Reason) (out : Unit) : Unit :=
  match out with
  | UnitOk h [mkItem id KQ (DQ _)] => UnitOk h [mkItem id KQ (DW why)]
  | _ => out
  end.
Definition omit_T (why : Reason) (out : Unit) : Unit :=
  match out with
  | UnitOk h [x; mkItem id (KT qr) (DT _)] => UnitOk h [x; mkItem id (KT qr) (DW why)]
  | _ => out
  end.

Example admissible_unit : forall why,
  let u := unit_T b1 b0 in
  let out := omit_unit why (gate_a P0 (env_i b0) u) in
  out = UnitW why /\ Admissible_a P0 (env_i b0) u out.
Proof.
  intro why. cbn zeta. rewrite witness_i_P0.
  split; [reflexivity|intros h xs E; discriminate E].
Qed.

Example admissible_Q : forall why,
  let u := unit_Q b3 in
  let out := omit_Q why (gate_a P0 env_iii u) in
  out = UnitOk hdr_w [mkItem qid KQ (DW why)] /\
  Admissible_a P0 env_iii u out /\ AdmQ P0 M3 Pi_w c_w t_w sq_iii q_iii.
Proof.
  intro why. cbn zeta. rewrite witness_iii_P0.
  destruct P0_iii as ((D & A & _) & Q & _).
  split; [reflexivity|]. split; [|exact Q].
  intros h xs E. injection E as <- <-. exists sk3.
  split; [exact D|]. split; [exact A|]. split; [reflexivity|]. split; [reflexivity|].
  intros [|i] x s X S.
  - injection X as <-. injection S as <-.
    split; [intros q F; discriminate F|].
    split; [intros tr F; discriminate F|intros id tag bytes F; discriminate F].
  - destruct i; discriminate X.
Qed.

(* Keep the witnesses for AT2–AT8. AT1 looks strictly backwards and
   therefore still reads exactly the same slot in the changed list. *)
Lemma same_basis : forall d,
  AdmT_a P0 (env_i b0) (pay (unit_T b1 b0)) (pair_items q_i d) 1 translation_item trans_w.
Proof.
  intro d. destruct P0_i as (_ & _ & AT & _).
  destruct AT as (j & q & b & tp & r & src & vt & vd & (LT & X) & REST).
  assert (j = 0) by lia. subst j.
  exists 0, q, b, tp, r, src, vt, vd. exact (conj (conj LT X) REST).
Qed.

Example admissible_T : forall why,
  let u := unit_T b1 b0 in
  let original := gate_a P0 (env_i b0) u in
  let out := omit_T why original in
  out = UnitOk hdr_w (pair_items q_i (DW why)) /\
  Admissible_a P0 (env_i b0) u out /\
  AdmT_a P0 (env_i b0) (pay u) (pair_items q_i (DW why)) 1 translation_item trans_w /\
  hiQ out = hiQ original /\ view out <> view original.
Proof.
  intro why. cbn zeta. rewrite witness_i_P0.
  destruct P0_i as ((D & A & _) & (Q & _) & _).
  split; [reflexivity|]. split.
  - intros h xs E. injection E as <- <-. exists sk1.
    split; [exact D|]. split; [exact A|]. split; [reflexivity|]. split; [reflexivity|].
    intros [|[|i]] x s X S.
    + injection X as <-. injection S as <-.
      split; [intros q F; injection F as <-; exact Q|].
      split; [intros tr F; discriminate F|intros id tag bytes F; discriminate F].
    + injection X as <-. injection S as <-.
      split; [intros q F; discriminate F|].
      split; [intros tr F; discriminate F|intros id tag bytes F; discriminate F].
    + destruct i; discriminate X.
  - split; [apply same_basis|]. split; [reflexivity|discriminate].
Qed.

(* Negative control. With DT retained, dropping DQ destroys AT1. *)
Example lost_basis : forall why,
  ~ Admissible_a P0 (env_i b0) (unit_T b1 b0)
    (UnitOk hdr_w [mkItem qid KQ (DW why); mkItem tid (KT qid) (DT trans_w)]).
Proof.
  intros why A. destruct (A _ _ eq_refl) as (sk & D & _ & _ & _ & CHECK).
  change (Some sk1 = Some sk) in D. injection D as <-.
  destruct (CHECK 1 (mkItem tid (KT qid) (DT trans_w)) translation_item eq_refl eq_refl)
    as (_ & T & _).
  destruct (T trans_w eq_refl) as (j & q & b & tp & r & src & vt & vd & (LT & X) & _).
  assert (j = 0) by lia. subst j. discriminate X.
Qed.

Theorem refute_unit : forall why, ~ (forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h items,
    omit_unit why (gate_a p e u) = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk)).
Proof.
  intros why U. destruct P0_i as ((D & A & _) & _).
  destruct (U P0 (env_i b0) (unit_T b1 b0) sk1 D A) as (h & xs & E & _).
  rewrite (proj1 (admissible_unit why)) in E. discriminate E.
Qed.

Theorem refute_Q : forall why, ~ (forall p e u sk h items i id ev off len pr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  omit_Q why (gate_a p e u) = UnitOk h items ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
  exists x, nth_error items i = Some x /\
    forall q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e)
      (SQ id ev off len pr) q -> item_dec x = DQ q).
Proof.
  intros why ISSUE. destruct P0_iii as ((D & A & _) & _).
  destruct (admissible_Q why) as (OUT & _ & Q).
  destruct (ISSUE P0 env_iii (unit_Q b3) sk3 _ _ 0 qid (mkId 3) 0 1 None D A OUT eq_refl)
    as (x & X & ALL).
  injection X as <-. specialize (ALL q_iii Q). discriminate ALL.
Qed.

Theorem refute_T : forall why, ~ (forall p e u sk h items i id qr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  omit_T why (gate_a p e u) = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  exists x, nth_error items i = Some x /\
    forall tr, AdmT_a p e (pay u) items i (ST id qr) tr -> item_dec x = DT tr).
Proof.
  intros why ISSUE. destruct P0_i as ((D & A & _) & _).
  destruct (admissible_T why) as (OUT & _ & AT & _).
  destruct (ISSUE P0 (env_i b0) (unit_T b1 b0) sk1 _ _ 1 tid qid D A OUT eq_refl)
    as (x & X & ALL).
  injection X as <-. specialize (ALL trans_w AT). discriminate ALL.
Qed.

(* T4_b, T4c_b and T4r_b of ../../E0B.md together leave one output for every input, the one of gate_b.
   And the two negative consequences of T4_b, which the text states without a name in Rocq. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec PepSpec AdmissibleA FirstFailureSpec
  E0bReview E0bGate CheckForce CheckStatus CheckGate CheckChange E0bTheorems CheckTheorems.
Import ListNotations.

Section Output.
Variables (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit).

(* T4c_b as a property of any candidate U. *)
Definition Complete (U : UnitB) : Prop := forall sk, G_ok p e u sk ->
  exists h items, U = UnitOkB h items /\
    (forall i id ev off len pr, nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
      exists x, nth_error items i = Some x /\ forall q, ib_dec x = DQb q <->
        AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q) /\
    (forall i id qr, nth_error (sk_items sk) i = Some (ST id qr) ->
      exists x, nth_error items i = Some x /\ forall tr, ib_dec x = DTb tr <->
        AdmT_b p rp e rv (pay u) items i (ST id qr) tr).
Definition Allowed (U : UnitB) : Prop :=
  Admissible_b p rp e rv u U /\ Reasons p rp e rv u U /\ Complete U.

Lemma same_dec d d' : (forall q, d = DQb q <-> d' = DQb q) -> (forall t, d = DTb t <-> d' = DTb t) ->
  (forall w, d = DWb w <-> d' = DWb w) -> d = d'.
Proof.
  intros Q T W. destruct d as [q|t|w]; symmetry; [now apply Q|now apply T|now apply W].
Qed.
Lemma adm_earlier l l' i s tr : (forall j, j < i -> nth_error l j = nth_error l' j) ->
  AdmT_b p rp e rv (pay u) l i s tr -> AdmT_b p rp e rv (pay u) l' i s tr.
Proof.
  intros E. destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy].
  intros (j & q & b & tp & r & src & vT & vD & [J N] & Rest).
  exists j, q, b, tp, r, src, vT, vD. split; [|exact Rest]. split; [exact J|]. now rewrite <- E.
Qed.
Lemma quotes_earlier l l' i : (forall j, j < i -> nth_error l j = nth_error l' j) ->
  forall qr j q, AT1 (quotes_of l') i j qr q <-> AT1 (quotes_of l) i j qr q.
Proof.
  intros E qr j q. unfold AT1, quotes_of. rewrite !nth_error_map.
  split; intros [J N]; (split; [exact J|]); [now rewrite (E j J)|now rewrite <- (E j J)].
Qed.
Lemma reason_earlier l l' i s w : (forall j, j < i -> nth_error l j = nth_error l' j) ->
  (First_b p rp e rv (pay u) l i s w <-> First_b p rp e rv (pay u) l' i s w).
Proof.
  intro E. destruct w as [w|w]; cbn [First_b].
  - destruct s as [id ev off len pr|id qr|id g b]; [reflexivity| |reflexivity].
    symmetry. apply (TS_same p e (pay u) (quotes_of l) (quotes_of l') i id qr).
    intros j q. now apply quotes_earlier.
  - destruct s as [id ev off len pr|id qr|id g b]; [reflexivity| |reflexivity].
    destruct (TS_same p e (pay u) (quotes_of l) (quotes_of l') i id qr) as [P _];
      [intros j q; now apply quotes_earlier|].
    split; intros (x & X & F); exists x; (split; [now apply P|exact F]).
Qed.

Theorem one_output U U' : Allowed U -> Allowed U' -> U = U'.
Proof.
  intros (Ad & Re & Co) (Ad' & Re' & Co').
  destruct U as [h l|w].
  2: { destruct (proj1 (proj1 Re w) eq_refl) as (w0 & E & F). symmetry. apply (proj1 Re'). now exists w0. }
  destruct U' as [h' l'|w'].
  2: { destruct (proj1 (proj1 Re' w') eq_refl) as (w0 & E & F). apply (proj1 Re). now exists w0. }
  destruct (Ad h l eq_refl) as (sk & D & AU & Eh & AL & Each).
  destruct (Ad' h' l' eq_refl) as (sk' & D' & _ & Eh' & AL' & Each').
  rewrite D in D'. injection D' as <-.
  assert (G_ok p e u sk) as OK by now split.
  destruct (Co sk OK) as (h1 & l1 & E1 & CQ & CT). injection E1 as <- <-.
  destruct (Co' sk OK) as (h2 & l2 & E2 & CQ' & CT'). injection E2 as <- <-.
  destruct (proj2 Re sk OK) as (h3 & l3 & E3 & _ & _ & W). injection E3 as <- <-.
  destruct (proj2 Re' sk OK) as (h4 & l4 & E4 & _ & _ & W'). injection E4 as <- <-.
  f_equal; [now rewrite Eh, Eh'|]. apply nth_error_ext. intro i.
  induction i as [i IH] using lt_wf_ind.
  pose proof (f_equal (fun x => nth_error x i) AL) as A.
  pose proof (f_equal (fun x => nth_error x i) AL') as A'. cbn beta in A, A'.
  rewrite !nth_error_map in A, A'.
  destruct (nth_error (sk_items sk) i) as [s|] eqn:S; cbn [option_map] in A, A'.
  2: { destruct (nth_error l i); [discriminate|]. destruct (nth_error l' i); [discriminate|reflexivity]. }
  destruct (nth_error l i) as [x|] eqn:X; [|discriminate].
  destruct (nth_error l' i) as [x'|] eqn:X'; [|discriminate].
  injection A as Ap Ak. injection A' as Ap' Ak'. f_equal.
  enough (ib_dec x = ib_dec x') as Ed.
  { destruct x as [x1 x2 x3], x' as [y1 y2 y3]. cbn [ib_pid ib_kind ib_dec] in *. congruence. }
  destruct (W i s S) as (y & Y & Wy). rewrite X in Y. injection Y as <-.
  destruct (W' i s S) as (y' & Y' & Wy'). rewrite X' in Y'. injection Y' as <-.
  destruct (Each i x s X S) as (Eq & Et & Ex). destruct (Each' i x' s X' S) as (Eq' & Et' & Ex').
  apply same_dec.
  - destruct s as [id ev off len pr|id qr|id g b].
    + destruct (CQ _ _ _ _ _ _ S) as (z & Z & Q). rewrite X in Z. injection Z as <-.
      destruct (CQ' _ _ _ _ _ _ S) as (z' & Z' & Q'). rewrite X' in Z'. injection Z' as <-.
      intro q. now rewrite Q, Q'.
    + intro q. split; intro H; [now apply Eq in H|now apply Eq' in H].
    + intro q. split; intro H; [now apply Eq in H|now apply Eq' in H].
  - destruct s as [id ev off len pr|id qr|id g b].
    + intro t. split; intro H; [now apply Et in H|now apply Et' in H].
    + destruct (CT _ _ _ S) as (z & Z & T). rewrite X in Z. injection Z as <-.
      destruct (CT' _ _ _ S) as (z' & Z' & T'). rewrite X' in Z'. injection Z' as <-.
      intro t. rewrite T, T'. split; apply adm_earlier; intros j J; [now apply IH|symmetry; now apply IH].
    + intro t. split; intro H; [now apply Et in H|now apply Et' in H].
  - intro w. rewrite Wy, Wy'. apply reason_earlier. intros j J. now apply IH.
Qed.
Theorem the_output_of_gate_b U : Allowed U <-> U = gate_b p rp e rv u.
Proof.
  assert (Allowed (gate_b p rp e rv u)) as B.
  { split; [apply gate_b_is_admissible|]. split; [apply T4r_with_reviews|].
    intros sk [D AU]. exact (gate_b_is_complete p rp e rv u sk D AU). }
  split; [intro A; exact (one_output U _ A B)|]. now intros ->.
Qed.

(* ---------- The consequences of T4_b ---------- *)
Theorem no_translation_without_a_registry h items i x tr : gate_b p rp e rv u = UnitOkB h items ->
  nth_error items i = Some x -> ib_dec x = DTb tr -> exists g, Has (env_policy e) rv g.
Proof.
  intros G N D. destruct x as [id k d]. cbn [ib_dec] in D. subst d.
  destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N) as (la & ta & j & q & _ & _ & _ & _ & _ & _ & S & _).
  destruct (trb_st tr); destruct S as [g [Hg _]]; now exists g.
Qed.
Theorem no_translation_with_an_objection h items i x tr j q : gate_b p rp e rv u = UnitOkB h items ->
  nth_error items i = Some x -> ib_dec x = DTb tr ->
  nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) ->
  forall g r, Has (env_policy e) rv g -> ~ Neg rp (env_policy e) (cc_b q tr) g r.
Proof.
  intros G N D J g r Hg Ng.
  destruct (T5_with_reviews _ _ _ _ _ _ _ G) as (_ & Tr & _). destruct x as [id k d].
  cbn [ib_dec] in D. subst d. destruct (Tr i id k tr N) as (j' & q' & (_ & _ & J' & _ & S & _) & _).
  destruct (gate_b_is_admissible p rp e rv u h items G) as (sk & _ & (_ & _ & _ & _ & WU) & _ & AL & _).
  assert (NoDup (map ib_pid items)) as ND.
  { apply (f_equal (map fst)) in AL. rewrite !map_map in AL. cbn [fst] in AL.
    change (map (fun x : ItemB => ib_pid x) items) with (map ib_pid items) in AL. rewrite AL.
    exact (proj1 WU). }
  assert (q' = q) as ->.
  { pose proof (nth_error_In _ _ J) as I. pose proof (nth_error_In _ _ J') as I'.
    assert (mkItemB (trb_qref tr) KQ (DQb q') = mkItemB (trb_qref tr) KQ (DQb q)) as E
      by exact (ManifestRefl.nodup_map_unique _ _ ib_pid items _ _ ND I' I eq_refl).
    now injection E. }
  destruct (trb_st tr); destruct S as [g' [Hg' [No _]]]; apply No; exists r;
    now rewrite (has_one _ _ _ _ Hg' Hg).
Qed.
End Output.

Print Assumptions one_output.
Print Assumptions the_output_of_gate_b.
Print Assumptions no_translation_without_a_registry.
Print Assumptions no_translation_with_an_objection.

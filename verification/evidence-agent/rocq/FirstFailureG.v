(* W13, T4r. First failing whole-unit check, A1-r5 §§9.2, 10.4. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec PolicySpec
  InputSpec AdmissibleA FirstFailureSpec FirstFailurePrefix FirstFailureRows
  ManifestRefl PolicyRefl InputRefl GateA GateAComplete T5Admissible.
Import PrefixNotations.

(* G1 determines the skeleton. Each later Pass keeps it and adds one
   independent fact, in the order in which the rows were reached. *)
Local Ltac unpack_G P :=
  lazymatch type of P with
  | Prefix _ 0 ?w => cbn [Prefix] in P; subst w
  | Prefix _ (S _) ?w =>
      let v := fresh "prev" in
      let A := fresh "passed" in
      destruct P as (_ & v & P & A);
      unpack_G P;
      cbn [Pass row_at row_pass FirstFailureSpec.G require_row keep] in A;
      lazymatch type of A with
      | exists _, _ => destruct A as (? & ? & ->)
      | _ /\ _ => destruct A as [? ->]
      end
  end.

Lemma G_full_prefix : forall p e u w,
  Prefix (FirstFailureSpec.G p e u) 6 w <->
  exists sk, w = GSk sk /\ G_ok p e u sk.
Proof.
  intros p e u w. split.
  - intro P. unpack_G P. eexists. split; [reflexivity|].
    unfold G_ok, AdmUnit. auto 6.
  - intros (sk & -> & D & K & A & F & C & S).
    do 5 (eapply prefix_step with (w := GSk sk);
      [cbn [row_count FirstFailureSpec.G]; lia| |now split]).
    apply prefix_step with (w := Start).
    + cbn [row_count FirstFailureSpec.G]. lia.
    + reflexivity.
    + now exists sk.
Qed.

Lemma G_success : forall p e u,
  Success (FirstFailureSpec.G p e u) <-> exists sk, G_ok p e u sk.
Proof.
  intros p e u. split.
  - intros [w P]. apply G_full_prefix in P as (sk & _ & H). now exists sk.
  - intros [sk H]. exists (GSk sk). apply G_full_prefix. now exists sk.
Qed.

(* Only reflect the passed prefix and the current failure. Later tests
   are unrestricted, in particular if G2 and G3 fail together. *)
Lemma G_first_code : forall p e u why,
  First (FirstFailureSpec.G p e u) why -> gate_a p e u = UnitW why.
Proof.
  intros p e u why (k & B & w & P & F). cbn [row_count FirstFailureSpec.G] in B.
  destruct k as [|[|[|[|[|[|k]]]]]]; [..|lia];
    unpack_G P; cbn [Fail row_at row_fail FirstFailureSpec.G require_row keep] in F;
    destruct F as [N ->]; unfold gate_a, preflight;
    repeat match goal with
           | D : gp_dec_sk _ _ = Some _ |- _ => rewrite D
           | K : WF_K _ _ _ |- _ => apply L3_5 in K; rewrite K
           | A : WF_Policy _ _ |- _ => apply L5_4 in A; rewrite A
           | T : Fresh _ _ |- _ => apply L5_6 in T; rewrite T
           | C : WF_c _ _ |- _ => apply L6_1 in C; rewrite C
           end.
  - now rewrite N.
  - apply (false_ref _ _ (L3_5 _ _ _)) in N. now rewrite N.
  - apply (false_ref _ _ (L5_4 _ _)) in N. now rewrite N.
  - apply (false_ref _ _ (L5_6 _ _)) in N. now rewrite N.
  - apply (false_ref _ _ (L6_1 _ _)) in N. now rewrite N.
  - apply (false_ref _ _ (L7_1 _ _ _)) in N. now rewrite N.
Qed.

Theorem T4r_unit : forall p e u,
  UnitObservation (FirstFailureSpec.G p e u) (gate_a p e u).
Proof.
  intros p e u why. split; [|apply G_first_code].
  intro OUT. destruct (chain_outcome _ (G_rows p e u)) as [[SUC _]|[_ (code & F & _)]].
  - apply G_success in SUC as (sk & D & A).
    destruct (T4c_unit p e u sk D A) as (h & items & E & _). congruence.
  - pose proof (G_first_code p e u code F) as E.
    rewrite OUT in E. injection E as ->. exact F.
Qed.

(* F-002. This also covers every further combination of failures at G3–G6. *)
Corollary G2_priority : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  ~ WF_K (gp_scheme p) (gp_gbw p) (env_m e) ->
  gate_a p e u = UnitW invalid_snapshot /\
  ~ First (FirstFailureSpec.G p e u) invalid_policy.
Proof.
  intros p e u sk D N.
  assert (OUT : gate_a p e u = UnitW invalid_snapshot).
  { apply T4r_unit. apply first_at with (k := 1) (w := GSk sk).
    - cbn [row_count FirstFailureSpec.G]. lia.
    - apply prefix_step with (w := Start).
      + cbn [row_count FirstFailureSpec.G]. lia.
      + reflexivity.
      + now exists sk.
    - now split. }
  split; [exact OUT|]. intro F. apply G_first_code in F. congruence.
Qed.

(* G7–G9. Transfer the G6 pid invariant along the very alignment supplied
   by T4c_unit. K1 is the first clause of G2. *)
Lemma G_output : forall p e u sk, G_ok p e u sk ->
  exists h items,
    gate_a p e u = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
          (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk) /\
    K1 (env_m e) /\ NoDup (map item_pid items).
Proof.
  intros p e u sk [D A].
  destruct (T4c_unit p e u sk D A) as (h & items & OUT & HDR & AL).
  exists h, items. split; [exact OUT|]. split; [exact HDR|]. split; [exact AL|].
  destruct A as ([K _] & _ & _ & _ & ND & _).
  split; [exact K|]. now rewrite (aligned_pids _ _ AL).
Qed.

(* The same I supplies every slot and every TS1 lookup, even if a different
   position was withheld. The empty skeleton requires no position. *)
Theorem item_outcome : forall p e u sk h items i s,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some s ->
  let C := ItemChain p e (pay u) items i s in
  (exists x, nth_error items i = Some x) /\
  Determinate C /\
  ((Success C /\ forall why, ~ First C why) \/
   (~ Success C /\ exists! why, First C why)).
Proof.
  intros p e u sk h items i s OK OUT POS C.
  destruct (G_output p e u sk OK) as (h' & xs & E & _ & _ & K & ND).
  rewrite OUT in E. injection E as _ <-.
  split.
  - destruct OK as [D A].
    rewrite (gate_items p e u sk h items D A OUT), !nth_error_map, POS.
    eexists. reflexivity.
  - assert (ROWS : Determinate C).
    { unfold C. destruct s; cbn [ItemChain].
      - now apply QS_rows.
      - now apply TS_rows.
      - apply SX_rows. }
    exact (conj ROWS (chain_outcome C ROWS)).
Qed.

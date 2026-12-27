(* Independent final review of W10 (T4c, A1-r5 §13.2), candidate
   75e9b268ef3c64e85f0b79964bd5cd0bfd21785b. Built on top of the candidate
   modules in a temporary directory outside the repository. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec AdmissibleA
  GateA GateASound GateAComplete HiQSpec ExamplesA ExamplesW4 ExamplesW10.
From Idris Require ExamplesW5 ExamplesW7.
Import ListNotations.

(* R1. The literal reading of §13.2 and of the task: one pair h, I; every
   index below |S| has an element of I; for every element x of I at a
   skeleton position (universally, not just for a chosen x), each admissible
   value is the decision. No case guard: AdmQ and AdmT_a are False on the
   other forms, so this is the exact converse of the per-item clause of
   Admissible_a. Derived from the candidate's T4c only. *)
Theorem T4c_literal : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h items,
    gate_a p e u = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk) /\
    (forall i, i < length (sk_items sk) -> exists x, nth_error items i = Some x) /\
    (forall i s x, nth_error (sk_items sk) i = Some s -> nth_error items i = Some x ->
      (forall q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q ->
         item_dec x = DQ q) /\
      (forall tr, AdmT_a p e (pay u) items i s tr -> item_dec x = DT tr)).
Proof.
  intros p e u sk DEC ADM.
  destruct (T4c p e u sk DEC ADM) as (h & items & OUT & HDR & AL & QS & TS).
  exists h, items. split; [exact OUT|]. split; [exact HDR|]. split; [exact AL|].
  split.
  - intros i LT. apply (f_equal (@length _)) in AL. rewrite !length_map in AL.
    destruct (nth_error items i) as [x|] eqn:X; [now exists x|].
    apply nth_error_None in X. lia.
  - intros i s x S X. destruct s as [id ev off len pr|id qr|id tag bytes].
    + destruct (QS i id ev off len pr S) as (x' & X' & Q).
      rewrite X in X'. injection X' as <-. split; [exact Q|].
      intros tr T. cbn [AdmT_a] in T. contradiction.
    + destruct (TS i id qr S) as (x' & X' & T).
      rewrite X in X'. injection X' as <-. split; [|exact T].
      intros q Q. cbn [AdmQ] in Q. contradiction.
    + split; intros ? F; cbn [AdmQ AdmT_a] in F; contradiction.
Qed.

(* R2. With T4, the outcome at an SQ or ST slot is fixed up to the reason:
   an allowed value exactly when one is admissible, otherwise some DW. *)
Theorem slot_outcome_Q : forall p e u sk h items i x id ev off len pr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
  nth_error items i = Some x ->
  (forall q, item_dec x = DQ q <->
     AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q) /\
  ((exists w, item_dec x = DW w) <->
     ~ exists q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q).
Proof.
  intros p e u sk h items i x id ev off len pr DEC ADM OUT S X.
  destruct (T4c_Q_iff p e u sk h items i id ev off len pr DEC ADM OUT S) as (x' & X' & IFF).
  rewrite X in X'. injection X' as <-.
  split; [exact IFF|]. split.
  - intros (w & W) (q & Q). apply IFF in Q. congruence.
  - intro NONE. destruct (item_dec x) as [q|tr|w] eqn:D.
    + exfalso. apply NONE. exists q. apply IFF. reflexivity.
    + exfalso. pose proof (T4 p e u) as A. rewrite OUT in A.
      destruct (A h items eq_refl) as (sk' & DEC' & _ & _ & _ & CHECK).
      rewrite DEC in DEC'. injection DEC' as <-.
      destruct (CHECK i x _ X S) as (_ & T & _). specialize (T tr D).
      cbn [AdmT_a] in T. exact T.
    + now exists w.
Qed.

Theorem slot_outcome_T : forall p e u sk h items i x id qr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  nth_error items i = Some x ->
  (forall tr, item_dec x = DT tr <-> AdmT_a p e (pay u) items i (ST id qr) tr) /\
  ((exists w, item_dec x = DW w) <-> ~ exists tr, AdmT_a p e (pay u) items i (ST id qr) tr).
Proof.
  intros p e u sk h items i x id qr DEC ADM OUT S X.
  destruct (T4c_T_iff p e u sk h items i id qr DEC ADM OUT S) as (x' & X' & IFF).
  rewrite X in X'. injection X' as <-.
  split; [exact IFF|]. split.
  - intros (w & W) (tr & T). apply IFF in T. congruence.
  - intro NONE. destruct (item_dec x) as [q|tr|w] eqn:D.
    + exfalso. pose proof (T4 p e u) as A. rewrite OUT in A.
      destruct (A h items eq_refl) as (sk' & DEC' & _ & _ & _ & CHECK).
      rewrite DEC in DEC'. injection DEC' as <-.
      destruct (CHECK i x _ X S) as (Q & _ & _). specialize (Q q D).
      cbn [AdmQ] in Q. exact Q.
    + exfalso. apply NONE. exists tr. apply IFF. reflexivity.
    + now exists w.
Qed.

(* R3. A fourth output substitution beyond F-001: in the shared-basis run
   of ExamplesW10.shared_both drop only the last DT (position 2), keeping
   the DQ and the neighbouring DT. Admissible_a (T4) accepts the result, G
   holds, second_t stays admissible on the changed list, hiQ is unchanged,
   and the TS part of T4c for the changed result is false. *)
Definition omit_last (why : Reason) (out : Unit) : Unit :=
  match out with
  | UnitOk h [a; b; mkItem id (KT qr) (DT _)] => UnitOk h [a; b; mkItem id (KT qr) (DW why)]
  | _ => out
  end.
Definition last_omitted (why : Reason) : list Item :=
  [mkItem qid KQ ok_quote; mkItem tid (KT qid) (DT ExamplesW5.t0);
   mkItem xid (KT qid) (DW why)].

Lemma shared_gate :
  gate_a shared_p ExamplesW5.env0 both_u = UnitOk header0 (shared_items (DT ExamplesW5.t0)).
Proof. vm_compute. reflexivity. Qed.

Example omit_last_admissible : forall why,
  omit_last why (gate_a shared_p ExamplesW5.env0 both_u) = UnitOk header0 (last_omitted why) /\
  Admissible_a shared_p ExamplesW5.env0 both_u
    (omit_last why (gate_a shared_p ExamplesW5.env0 both_u)) /\
  AdmT_a shared_p ExamplesW5.env0 (pay both_u) (last_omitted why) 2 (ST xid qid) second_t /\
  hiQ (omit_last why (gate_a shared_p ExamplesW5.env0 both_u)) =
    hiQ (gate_a shared_p ExamplesW5.env0 both_u).
Proof.
  intro why. rewrite shared_gate.
  pose proof shared_both as SB. cbn zeta in SB.
  destruct SB as ((D & A & _ & H) & (Q & _) & (T1 & _) & (T2 & _)).
  (* AT1 reads strictly earlier slots; only slot 0 holds a DQ. *)
  assert (MOVE : forall i s tr, i = 1 \/ i = 2 ->
    AdmT_a shared_p ExamplesW5.env0 (pay both_u) (shared_items (DT ExamplesW5.t0)) i s tr ->
    AdmT_a shared_p ExamplesW5.env0 (pay both_u) (last_omitted why) i s tr).
  { intros i s tr I AT. destruct s as [id ev off len pr|id qr|id tag bytes];
      cbn [AdmT_a] in AT |- *; try contradiction.
    destruct AT as (j & q & b & tp & r & src & vt & vd & (LT & X) & REST).
    assert (J0 : j = 0).
    { destruct I as [-> | ->]; [lia|].
      destruct j as [|[|j]]; [reflexivity| |lia]. cbn in X. discriminate X. }
    subst j. exists 0, q, b, tp, r, src, vt, vd. exact (conj (conj LT X) REST). }
  cbn [omit_last shared_items].
  split; [reflexivity|].
  split; [|split; [exact (MOVE 2 _ _ (or_intror eq_refl) T2)|reflexivity]].
  intros h ys E. injection E as <- <-. exists shared_sk.
  split; [exact D|]. split; [exact A|]. split; [exact H|]. split; [reflexivity|].
  intros [|[|[|i]]] x s X S.
  - injection X as <-. injection S as <-.
    split; [intros q F; injection F as <-; exact Q|].
    split; [intros tr F; discriminate F|intros id tag bytes F; discriminate F].
  - injection X as <-. injection S as <-.
    split; [intros q F; discriminate F|].
    split; [intros tr F; injection F as <-; exact (MOVE 1 _ _ (or_introl eq_refl) T1)|
            intros id tag bytes F; discriminate F].
  - injection X as <-. injection S as <-.
    split; [intros q F; discriminate F|].
    split; [intros tr F; discriminate F|intros id tag bytes F; discriminate F].
  - destruct i; discriminate X.
Qed.

Theorem refute_omit_last : forall why, ~ (forall p e u sk h items i id qr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  omit_last why (gate_a p e u) = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  exists x, nth_error items i = Some x /\
    forall tr, AdmT_a p e (pay u) items i (ST id qr) tr -> item_dec x = DT tr).
Proof.
  intros why ISSUE. pose proof shared_both as SB. cbn zeta in SB.
  destruct SB as ((D & A & _) & _).
  destruct (omit_last_admissible why) as (OUT & _ & AT & _).
  destruct (ISSUE shared_p ExamplesW5.env0 both_u shared_sk _ _ 2 xid qid D A OUT eq_refl)
    as (x & X & ALL).
  injection X as <-. specialize (ALL second_t AT). discriminate ALL.
Qed.

(* R4. Scope (DECISION §49): T4 and T4c do not fix reasons. Replace every
   DW reason at KQ and KT slots, and the unit-level reason, by
   malformed_unit. The changed gate still satisfies T4 and the full T4c
   formula for every p, e, u. *)
Definition blind_item (x : Item) : Item :=
  match item_kind x, item_dec x with
  | KX _, _ => x
  | _, DW _ => mkItem (item_pid x) (item_kind x) (DW malformed_unit)
  | _, _ => x
  end.
Definition blind (out : Unit) : Unit :=
  match out with
  | UnitOk h xs => UnitOk h (map blind_item xs)
  | UnitW _ => UnitW malformed_unit
  end.

Lemma blind_pid_kind : forall x,
  (item_pid (blind_item x), item_kind (blind_item x)) = (item_pid x, item_kind x).
Proof. intros [id [|qr|tag] [q|tr|w]]; reflexivity. Qed.

Lemma blind_allowed : forall x d, item_dec x = d -> (forall w, d <> DW w) ->
  blind_item x = x.
Proof.
  intros [id [|qr|tag] [q|tr|w]] d D N; cbn in D; subst d; try reflexivity;
    exfalso; exact (N w eq_refl).
Qed.

Lemma blind_dec_allowed : forall x d, (forall w, d <> DW w) ->
  item_dec (blind_item x) = d -> item_dec x = d.
Proof.
  intros [id [|qr|tag] [q|tr|w]] d N D; cbn in D |- *; try exact D;
    subst d; exfalso; exact (N _ eq_refl).
Qed.

Lemma blind_AT1 : forall xs i j qr q,
  AT1 (map blind_item xs) i j qr q <-> AT1 xs i j qr q.
Proof.
  intros xs i j qr q. unfold AT1. rewrite nth_error_map.
  split; intros (LT & X); split; try exact LT.
  - destruct (nth_error xs j) as [y|]; [|discriminate X].
    cbn [option_map] in X. injection X as X. f_equal.
    assert (DY : item_dec y = DQ q).
    { apply (blind_dec_allowed y (DQ q)); [intros w F; discriminate F|now rewrite X]. }
    transitivity (blind_item y); [|exact X].
    symmetry. apply (blind_allowed y (DQ q) DY). intros w F; discriminate F.
  - rewrite X. reflexivity.
Qed.

Lemma blind_AdmT : forall p e pay xs i s tr,
  AdmT_a p e pay (map blind_item xs) i s tr <-> AdmT_a p e pay xs i s tr.
Proof.
  intros p e pay xs i [id ev off len pr|id qr|id tag bytes] tr; cbn [AdmT_a];
    try (split; intro F; exact F).
  split; intros (j & q & b & tp & r & src & vt & vd & J & R);
    exists j, q, b, tp, r, src, vt, vd; split; try exact R.
  - exact (proj1 (blind_AT1 xs i j qr q) J).
  - exact (proj2 (blind_AT1 xs i j qr q) J).
Qed.

Theorem blind_T4 : forall p e u, Admissible_a p e u (blind (gate_a p e u)).
Proof.
  intros p e u h ys OUT. revert OUT.
  destruct (gate_a p e u) as [h0 xs|w] eqn:G; intro OUT; cbn [blind] in OUT;
    [|discriminate OUT].
  injection OUT as <- <-.
  pose proof (T4 p e u) as A. rewrite G in A.
  destruct (A h0 xs eq_refl) as (sk & DEC & ADM & HDR & AL & CHECK).
  exists sk. split; [exact DEC|]. split; [exact ADM|]. split; [exact HDR|].
  split.
  - rewrite map_map, <- AL. apply map_ext. exact blind_pid_kind.
  - intros i y s Y S. rewrite nth_error_map in Y.
    destruct (nth_error xs i) as [x|] eqn:X; [|discriminate Y].
    cbn [option_map] in Y. injection Y as <-.
    destruct (CHECK i x s X S) as (Q & T & SX). split; [|split].
    + intros q D. apply Q.
      apply (blind_dec_allowed x (DQ q)); [intros w F; discriminate F|exact D].
    + intros tr D. apply (proj2 (blind_AdmT p e (pay u) xs i s tr)). apply T.
      apply (blind_dec_allowed x (DT tr)); [intros w F; discriminate F|exact D].
    + intros id tag bytes E. subst s. specialize (SX id tag bytes eq_refl).
      assert (K : item_kind x = KX tag).
      { pose proof (f_equal (fun l => nth_error l i) AL) as P. cbn beta in P.
        rewrite !nth_error_map, X, S in P. cbn [option_map] in P.
        injection P as _ K. exact K. }
      destruct x as [xp xk xd]. cbn in K. subst xk. cbn in SX |- *. exact SX.
Qed.

Theorem blind_T4c : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h items,
    blind (gate_a p e u) = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk) /\
    (forall i id ev off len pr,
      nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
      exists x, nth_error items i = Some x /\
        forall q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e)
          (SQ id ev off len pr) q -> item_dec x = DQ q) /\
    (forall i id qr,
      nth_error (sk_items sk) i = Some (ST id qr) ->
      exists x, nth_error items i = Some x /\
        forall tr, AdmT_a p e (pay u) items i (ST id qr) tr -> item_dec x = DT tr).
Proof.
  intros p e u sk DEC ADM.
  destruct (T4c p e u sk DEC ADM) as (h & xs & OUT & HDR & AL & QS & TS).
  exists h, (map blind_item xs). rewrite OUT. split; [reflexivity|].
  split; [exact HDR|]. split.
  - rewrite map_map, <- AL. apply map_ext. exact blind_pid_kind.
  - split.
    + intros i id ev off len pr S. destruct (QS i id ev off len pr S) as (x & X & Q).
      exists (blind_item x). rewrite nth_error_map, X. split; [reflexivity|].
      intros q AQ.
      rewrite (blind_allowed x (DQ q)); [exact (Q q AQ)|exact (Q q AQ)|].
      intros w F; discriminate F.
    + intros i id qr S. destruct (TS i id qr S) as (x & X & T).
      exists (blind_item x). rewrite nth_error_map, X. split; [reflexivity|].
      intros tr AT. apply (proj1 (blind_AdmT p e (pay u) xs i (ST id qr) tr)) in AT.
      rewrite (blind_allowed x (DT tr)); [exact (T tr AT)|exact (T tr AT)|].
      intros w F; discriminate F.
Qed.

(* The changed gate differs from §10 on a computed DW: the conflict without
   fallback of ExamplesW10 gives unverified_page in gate_a. *)
Example blind_differs :
  gate_a (page_p false) page_env no_payload =
    UnitOk header0 [mkItem qid KQ (DW unverified_page)] /\
  blind (gate_a (page_p false) page_env no_payload) =
    UnitOk header0 [mkItem qid KQ (DW malformed_unit)].
Proof. split; vm_compute; reflexivity. Qed.

(* R5. Claims of AUDIT.md checked by computation. *)
Example audit_facts :
  q_off ExamplesW7.q_iii = 0 /\ q_aoff ExamplesW7.q_iii = 1 /\
  gp_nmax shared_p = 3 /\ tid = mkId 2 /\ xid = mkId 3 /\
  q_vu textonly_quote = 28.
Proof. vm_compute. repeat split. Qed.

Print Assumptions T4c_literal.
Print Assumptions slot_outcome_Q.
Print Assumptions slot_outcome_T.
Print Assumptions omit_last_admissible.
Print Assumptions refute_omit_last.
Print Assumptions blind_T4.
Print Assumptions blind_T4c.
Print Assumptions blind_differs.
Print Assumptions audit_facts.

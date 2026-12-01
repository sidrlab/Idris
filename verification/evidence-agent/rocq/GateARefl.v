From Stdlib Require Import List Bool Arith.
From Idris Require Import Types W2Types ManifestAlg TextSpec TextAlg TextRefl
  BoundarySpec BoundaryAlg BoundaryRefl PolicyTypes PolicySpec PolicyAlg PolicyRefl
  SegSpec SegAlg SegRefl GateA.
Import ListNotations.

(* The same fully reflected outcome is used at all three release checks. *)
Definition ReleaseResult (pi : Policy) (rq : Req) (result : option Reason) : Prop :=
  match result with
  | None => EvalResult pi rq Allow
  | Some permission_denied => EvalResult pi rq (Deny RuleDenied)
  | Some permission_revoked => EvalResult pi rq (Deny Revoked)
  | Some permission_unknown => EvalResult pi rq Unknown
  | Some _ => False
  end.

Theorem release_result_ref : forall pi rq result,
  permission_reason (eval pi rq) = result <-> ReleaseResult pi rq result.
Proof.
  intros pi rq [reason|]; [destruct reason|]; cbn [ReleaseResult];
    try rewrite <- eval_result_ref;
    destruct (eval pi rq) as [|[|]|]; simpl; intuition discriminate.
Qed.

Theorem segment_ref : forall gbw e off g,
  segmentb gbw e off g = true <->
  BoundaryOK gbw e (off + seg_off g) /\ seg_tgt g <> [] /\
  valid (seg_tgt g) /\ ~ bidi_ctrl (seg_tgt g).
Proof.
  intros. rewrite <- L4_1, <- validb_spec, <- bidi_ctrlb_ref.
  unfold segmentb. destruct (bstat gbw e (off + seg_off g));
    destruct (seg_tgt g) as [|x xs];
    try solve [split; [discriminate|intros [H _]; discriminate]].
  - split; [discriminate|intros [_ [H _]]; congruence].
  - rewrite andb_true_iff, negb_true_iff.
    destruct (bidi_ctrlb (x :: xs)); intuition discriminate.
Qed.

Theorem segments_ref : forall p m q gs,
  segmentsb p m q gs = true <->
  exists e, lookup (q_ev q) m = Some e /\ Partition gs (q_len q) /\
    forall g, In g gs -> BoundaryOK (gp_gbw p) e (q_off q + seg_off g) /\
      seg_tgt g <> [] /\ valid (seg_tgt g) /\ ~ bidi_ctrl (seg_tgt g).
Proof.
  intros. unfold segmentsb. destruct (lookup (q_ev q) m) as [e|] eqn:E.
  - rewrite andb_true_iff, L10_1, forallb_forall.
    split.
    + intros [P S]. exists e. split; [reflexivity|]. split; [exact P|].
      intros g I. apply segment_ref. auto.
    + intros (e' & F & P & S). injection F as <-. split; [exact P|].
      intros g I. apply segment_ref. auto.
  - split; [discriminate|intros (? & F & _); discriminate].
Qed.

Lemma admitted_quote_has_entry : forall p m pi c t id ev off len preq q,
  admitQ p m pi c t id ev off len preq = DQ q ->
  exists e, lookup (q_ev q) m = Some e.
Proof.
  intros p m pi c t id ev off len preq q. unfold admitQ.
  destruct (lookup ev m) as [e|] eqn:E; [|discriminate].
  destruct (revEb pi (eid e) t),
    ((len =? 0) || (length (txt e) <? off + len)); try discriminate.
  destruct (boundary_failure _ _) as [why|]; [discriminate|].
  destruct (negb (opt_b (id_eqb (erev e)) (c_sel c))); [discriminate|].
  destruct (permission_reason (eval _ _)) as [why|]; [discriminate|].
  destruct (page_claim _ _ _ _ _ _ _) as [pg|]; [|discriminate].
  intros H. inversion H; subst q. exists e. exact E.
Qed.

(* A successful TS1 reached through G7 always has the TS7 lookup. *)
Theorem qr_basis_has_entry : forall p m pi c t ss qr q,
  find_basis qr (flat_map qr_row (map (plan_item p m pi c t) ss)) = Some q ->
  exists e, lookup (q_ev q) m = Some e.
Proof.
  intros p m pi c t ss qr q. unfold find_basis.
  destruct (find _ _) as [[id [q'|tr|why]]|] eqn:E; try discriminate.
  intros F. injection F as <-.
  apply find_some in E. destruct E as [I _].
  apply in_flat_map in I. destruct I as [s [M I]].
  apply in_map_iff in M. destruct M as [[pid ev off len preq|pid base|pid tag body] [<- _]];
    simpl in I; try contradiction.
  destruct I as [I|[]]. injection I as _ J.
  eapply admitted_quote_has_entry. exact J.
Qed.

Theorem gate_a_total : forall p e u, exists! result, gate_a p e u = result.
Proof. intros. exists (gate_a p e u). split; congruence. Qed.

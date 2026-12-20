(* Independent W13 definitions review (T4r, A1-r5 §§9.2, 10), candidate
   08781f46fcc8425af927909e827afcb6be643e7c. Built on top of the candidate
   library in a temporary directory outside the repository; changes nothing
   in the candidate and imports no algorithmic module. Checks:
   1. types and row counts of the new definitions;
   2. a second, flat transcription of the T4R tables (research/evidence-agent/
      T4R.md @ f2a22e54) written directly from the table text: the permission
      table by RevO/LiveDeny/LiveAllow/RevokedAllow, the count by an own
      fixpoint, RecBind/RecPol from §8.2, BoundaryOK from §4.2;
   3. First and Success of G, QS, TS and SX coincide with the flat
      transcription for every reason (both directions), and the full G
      prefix with data sk is G(sk);
   4. R coincides with a second transcription of the T4R formula written with
      «∀ i < length S», nth and the three conditional implications;
   5. sanity of the order on the conflict rows of T4R: G2/G3, QS2/QS5,
      QS3a/QS3b in both endpoint orders, TS2/TS3, TS8a/TS8b, SX;
   6. reading discipline: G ignores pay, H, O; TS reads only I[j] for j < i;
   7. domain notes: without K1 the QS chain has two first failures; R does
      not observe the constructor or value of a decision without DW.
   The flat transcription uses only the declarative layer (WF_K, WF_Policy,
   Fresh, WF_c, WF_unit, Permitted, LiveDeny, LiveAllow, RevokedAllow, RevO,
   RevE, Covered, PgCoh, Partition, valid, bidi_ctrl). The proofs of 3 and 4
   are the only places where the candidate's rows are unfolded. *)
From Stdlib Require Import List Arith Lia Setoid.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec
  BoundarySpec PolicySpec PageSpec InputSpec PepSpec SegSpec AdmissibleA
  FirstFailureSpec.
Import ListNotations.

(* ---------- 1. Types and row counts ---------- *)
Check (Pass : Chain -> nat -> PrefixData -> PrefixData -> Prop).
Check (Fail : Chain -> nat -> PrefixData -> Reason -> Prop).
Check (Prefix : Chain -> nat -> PrefixData -> Prop).
Check (First : Chain -> Reason -> Prop).
Check (Success : Chain -> Prop).
Check (G : GateParams -> Env -> RawUnit -> Chain).
Check (G_ok : GateParams -> Env -> RawUnit -> Sk -> Prop).
Check (QS : GateParams -> Env -> EvId -> nat -> nat -> option PageRequest -> Chain).
Check (TS : GateParams -> Env -> Payload -> list Item -> nat -> PropId -> PropId -> Chain).
Check (SXChain : Chain).
Check (ItemChain : GateParams -> Env -> Payload -> list Item -> nat -> SItem -> Chain).
Check (R : GateParams -> Env -> RawUnit -> Unit -> Prop).

Example row_counts : forall p e u ev off len preq pl I i id qr,
  row_count (G p e u) = 6 /\ row_count (QS p e ev off len preq) = 8 /\
  row_count (TS p e pl I i id qr) = 10 /\ row_count SXChain = 1.
Proof. repeat split. Qed.

(* ---------- 2. Flat transcription of T4R ---------- *)
Fixpoint cnt {A tag} (key : A -> Id tag) (x : Id tag) (xs : list A) : nat :=
  match xs with
  | [] => 0
  | y :: ys => (if Nat.eqb (id_nat (key y)) (id_nat x) then 1 else 0) + cnt key x ys
  end.

Lemma cnt_key_count : forall A tag (key : A -> Id tag) x xs,
  cnt key x xs = key_count key x xs.
Proof.
  intros A tag key x xs. unfold key_count. induction xs as [|y ys IH]; [reflexivity|].
  cbn [cnt map count_occ]. rewrite IH.
  destruct (key y) as [n] eqn:K, x as [m]. cbn [id_nat].
  destruct (id_eq_dec (mkId n) (mkId m)) as [E|E].
  - injection E as ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec n m) as [->|]; [congruence|reflexivity].
Qed.

Definition rq_of (c : RequestContext) (rv : RevId) (o : Op) (prv : option ProvId)
    (t : Time) : Req :=
  mkReq (c_subj c) rv o (c_ter c) (c_pur c) prv t.

(* Permission table: O_r, D, A, B. *)
Definition Or_ (pi : Policy) (rq : Req) : Prop := RevO pi (rq_obj rq) (rq_t rq).
Definition D_ (pi : Policy) (rq : Req) : Prop := exists r, LiveDeny pi r rq.
Definition A_ (pi : Policy) (rq : Req) : Prop := exists r, LiveAllow pi r rq.
Definition B_ (pi : Policy) (rq : Req) : Prop := exists r, RevokedAllow pi r rq.
Definition perm_pass (pi : Policy) (rq : Req) : Prop :=
  ~ Or_ pi rq /\ ~ D_ pi rq /\ A_ pi rq.
Definition perm_fail (pi : Policy) (rq : Req) (w : Reason) : Prop :=
  ((Or_ pi rq \/ (~ Or_ pi rq /\ ~ D_ pi rq /\ ~ A_ pi rq /\ B_ pi rq)) /\
     w = permission_revoked) \/
  (~ Or_ pi rq /\ D_ pi rq /\ w = permission_denied) \/
  (~ Or_ pi rq /\ ~ D_ pi rq /\ ~ A_ pi rq /\ ~ B_ pi rq /\ w = permission_unknown).

(* §4.2 and the QS3 definitions of T4R. *)
Definition bq (p : GateParams) (x : Entry) (a : nat) : option bool :=
  gp_gbw p (win x) (sotb x) (eotb x) (length (cl x) + a).
Definition BOK (p : GateParams) (x : Entry) (i : nat) : Prop :=
  bq p x i = Some true \/ (bq p x i = None /\ In (base x + i) (att x)).
Definition N_ (p : GateParams) (x : Entry) (off len : nat) : Prop :=
  exists a, (a = off \/ a = off + len) /\ bq p x a = Some false.
Definition U0_ (p : GateParams) (x : Entry) (off len : nat) : Prop :=
  exists a, (a = off \/ a = off + len) /\ bq p x a = None /\ ~ In (base x + a) (att x).
Definition Ent (m : Manifest) (ev : EvId) (x : Entry) : Prop :=
  In x (entries m) /\ eid x = ev.
Definition P_ (e : Env) (x : Entry) (off len : nat) (f : FacId) : Prop :=
  Covered (env_m e) (env_policy e) (env_t e) (erev x) f (base x + off) len /\
  PgCoh (env_m e) (env_policy e) (env_t e) (erev x) f (base x + off) len.

(* §8.2. *)
Definition RecBind_ (r : PepRecord) (c : RequestContext) (q : QuoteOut) (t : Time) : Prop :=
  rec_op r = external_model /\ rec_subj r = c_subj c /\ rec_ter r = c_ter c /\
  rec_pur r = c_pur c /\ rec_obj r = q_rev q /\ rec_aoff r = q_aoff q /\
  rec_len r = q_len q /\ rec_top r <= t.
Definition RecPol_ (s : Scheme) (hist : list Policy) (r : PepRecord) : Prop :=
  exists po, cnt policy_id (rec_ppid r) hist = 1 /\ In po hist /\
    policy_id po = rec_ppid r /\ WF_Policy s po /\ Fresh po (rec_top r) /\
    Permitted po (mkReq (rec_subj r) (rec_obj r) external_model (rec_ter r)
      (rec_pur r) (Some (rec_prov r)) (rec_top r)).
Definition SegOK_ (p : GateParams) (m : Manifest) (q : QuoteOut) (gs : list Seg) : Prop :=
  Partition gs (q_len q) /\ exists x, Ent m (q_ev q) x /\
    forall g, In g gs -> BOK p x (q_off q + seg_off g) /\ seg_tgt g <> [] /\
      valid (seg_tgt g) /\ ~ bidi_ctrl (seg_tgt g).
Definition Basis_ (I : list Item) (i : nat) (qr : PropId) (j : nat) (q : QuoteOut) : Prop :=
  j < i /\ nth_error I j = Some (mkItem qr KQ (DQ q)).


(* Each disjunct is one table row: all earlier rows pass with the data
   they add, this row fails with its code. *)
Definition G_first_flat (p : GateParams) (e : Env) (u : RawUnit) (w : Reason) : Prop :=
  (gp_dec_sk p (sb u) = None /\ w = malformed_unit) \/
  (exists sk, gp_dec_sk p (sb u) = Some sk /\
     ~ WF_K (gp_scheme p) (gp_gbw p) (env_m e) /\ w = invalid_snapshot) \/
  (exists sk, gp_dec_sk p (sb u) = Some sk /\
     WF_K (gp_scheme p) (gp_gbw p) (env_m e) /\
     ~ WF_Policy (gp_scheme p) (env_policy e) /\ w = invalid_policy) \/
  (exists sk, gp_dec_sk p (sb u) = Some sk /\
     WF_K (gp_scheme p) (gp_gbw p) (env_m e) /\ WF_Policy (gp_scheme p) (env_policy e) /\
     ~ Fresh (env_policy e) (env_t e) /\ w = stale_policy) \/
  (exists sk, gp_dec_sk p (sb u) = Some sk /\
     WF_K (gp_scheme p) (gp_gbw p) (env_m e) /\ WF_Policy (gp_scheme p) (env_policy e) /\
     Fresh (env_policy e) (env_t e) /\ ~ WF_c (gp_scheme p) (env_c e) /\
     w = invalid_context) \/
  (exists sk, gp_dec_sk p (sb u) = Some sk /\
     WF_K (gp_scheme p) (gp_gbw p) (env_m e) /\ WF_Policy (gp_scheme p) (env_policy e) /\
     Fresh (env_policy e) (env_t e) /\ WF_c (gp_scheme p) (env_c e) /\
     ~ WF_unit (gp_scheme p) (gp_nmax p) sk /\ w = invalid_unit).

Definition G_success_alt (p : GateParams) (e : Env) (u : RawUnit) (sk : Sk) : Prop :=
  gp_dec_sk p (sb u) = Some sk /\ WF_K (gp_scheme p) (gp_gbw p) (env_m e) /\
  WF_Policy (gp_scheme p) (env_policy e) /\ Fresh (env_policy e) (env_t e) /\
  WF_c (gp_scheme p) (env_c e) /\ WF_unit (gp_scheme p) (gp_nmax p) sk.

Definition QS_first_flat (p : GateParams) (e : Env) (ev : EvId) (off len : nat)
    (preq : option PageRequest) (w : Reason) : Prop :=
  (~ (exists x, Ent (env_m e) ev x) /\ w = missing_entry) \/
  (exists x, Ent (env_m e) ev x /\ RevE (env_policy e) ev (env_t e) /\
     w = evidence_revoked) \/
  (exists x, Ent (env_m e) ev x /\ ~ RevE (env_policy e) ev (env_t e) /\
     (len = 0 \/ off + len > length (txt x)) /\ w = bad_span) \/
  (exists x, Ent (env_m e) ev x /\ ~ RevE (env_policy e) ev (env_t e) /\
     1 <= len /\ off + len <= length (txt x) /\ N_ p x off len /\ w = bad_span) \/
  (exists x, Ent (env_m e) ev x /\ ~ RevE (env_policy e) ev (env_t e) /\
     1 <= len /\ off + len <= length (txt x) /\ ~ N_ p x off len /\
     U0_ p x off len /\ w = unverified_boundary) \/
  (exists x, Ent (env_m e) ev x /\ ~ RevE (env_policy e) ev (env_t e) /\
     1 <= len /\ off + len <= length (txt x) /\ ~ N_ p x off len /\
     ~ U0_ p x off len /\
     (exists rv, c_sel (env_c e) = Some rv /\ rv <> erev x) /\ w = context_mismatch) \/
  (exists x, Ent (env_m e) ev x /\ ~ RevE (env_policy e) ev (env_t e) /\
     1 <= len /\ off + len <= length (txt x) /\ ~ N_ p x off len /\
     ~ U0_ p x off len /\
     (c_sel (env_c e) = None \/ c_sel (env_c e) = Some (erev x)) /\
     perm_fail (env_policy e) (rq_of (env_c e) (erev x) citation None (env_t e)) w) \/
  (exists x, Ent (env_m e) ev x /\ ~ RevE (env_policy e) ev (env_t e) /\
     1 <= len /\ off + len <= length (txt x) /\ ~ N_ p x off len /\
     ~ U0_ p x off len /\
     (c_sel (env_c e) = None \/ c_sel (env_c e) = Some (erev x)) /\
     perm_pass (env_policy e) (rq_of (env_c e) (erev x) citation None (env_t e)) /\
     (exists f, preq = Some (mkPageRequest f false) /\ ~ P_ e x off len f) /\
     w = unverified_page).

Definition QS_success_alt (p : GateParams) (e : Env) (ev : EvId) (off len : nat)
    (preq : option PageRequest) (x : Entry) : Prop :=
  Ent (env_m e) ev x /\ ~ RevE (env_policy e) ev (env_t e) /\
  1 <= len /\ off + len <= length (txt x) /\ ~ N_ p x off len /\
  ~ U0_ p x off len /\
  (c_sel (env_c e) = None \/ c_sel (env_c e) = Some (erev x)) /\
  perm_pass (env_policy e) (rq_of (env_c e) (erev x) citation None (env_t e)) /\
  (preq = None \/ exists f fb, preq = Some (mkPageRequest f fb) /\
     (P_ e x off len f \/ fb = true)).

Definition TS_first_flat (p : GateParams) (e : Env) (pl : Payload) (I : list Item)
    (i : nat) (id qr : PropId) (w : Reason) : Prop :=
  (~ (exists j q, Basis_ I i qr j q) /\ w = missing_basis) \/
  (exists j q, Basis_ I i qr j q /\ cnt fst id pl = 0 /\ w = missing_payload) \/
  (exists j q, Basis_ I i qr j q /\ 2 <= cnt fst id pl /\ w = ambiguous_payload) \/
  (exists j q b, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = None /\ w = malformed_payload) \/
  (exists j q b tp, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 0 /\
     w = missing_record) \/
  (exists j q b tp, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ 2 <= cnt rec_id (tp_proc tp) (env_o e) /\
     w = ambiguous_record) \/
  (exists j q b tp r, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 1 /\
     In r (env_o e) /\ rec_id r = tp_proc tp /\
     ~ (RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp) /\
     w = record_mismatch) \/
  (exists j q b tp r, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 1 /\
     In r (env_o e) /\ rec_id r = tp_proc tp /\
     RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp /\
     ~ RecPol_ (gp_scheme p) (env_h e) r /\ w = invalid_record) \/
  (exists j q b tp r, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 1 /\
     In r (env_o e) /\ rec_id r = tp_proc tp /\
     RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp /\
     RecPol_ (gp_scheme p) (env_h e) r /\
     gp_parseT p (rec_resp r) = None /\ w = malformed_response) \/
  (exists j q b tp r gs, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 1 /\
     In r (env_o e) /\ rec_id r = tp_proc tp /\
     RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp /\
     RecPol_ (gp_scheme p) (env_h e) r /\
     gp_parseT p (rec_resp r) = Some gs /\ ~ SegOK_ p (env_m e) q gs /\
     w = bad_segmentation) \/
  (exists j q b tp r gs, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 1 /\
     In r (env_o e) /\ rec_id r = tp_proc tp /\
     RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp /\
     RecPol_ (gp_scheme p) (env_h e) r /\
     gp_parseT p (rec_resp r) = Some gs /\ SegOK_ p (env_m e) q gs /\
     perm_fail (env_policy e) (rq_of (env_c e) (q_rev q) translation None (env_t e)) w) \/
  (exists j q b tp r gs, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 1 /\
     In r (env_o e) /\ rec_id r = tp_proc tp /\
     RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp /\
     RecPol_ (gp_scheme p) (env_h e) r /\
     gp_parseT p (rec_resp r) = Some gs /\ SegOK_ p (env_m e) q gs /\
     perm_pass (env_policy e) (rq_of (env_c e) (q_rev q) translation None (env_t e)) /\
     perm_fail (env_policy e)
       (rq_of (env_c e) (q_rev q) derived_display (Some (rec_prov r)) (env_t e)) w).

Definition TS_success_alt (p : GateParams) (e : Env) (pl : Payload) (I : list Item)
    (i : nat) (id qr : PropId) : Prop :=
  exists j q b tp r gs, Basis_ I i qr j q /\ cnt fst id pl = 1 /\ In (id, b) pl /\
     gp_dec_tp p b = Some tp /\ cnt rec_id (tp_proc tp) (env_o e) = 1 /\
     In r (env_o e) /\ rec_id r = tp_proc tp /\
     RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp /\
     RecPol_ (gp_scheme p) (env_h e) r /\
     gp_parseT p (rec_resp r) = Some gs /\ SegOK_ p (env_m e) q gs /\
     perm_pass (env_policy e) (rq_of (env_c e) (q_rev q) translation None (env_t e)) /\
     perm_pass (env_policy e)
       (rq_of (env_c e) (q_rev q) derived_display (Some (rec_prov r)) (env_t e)).

(* T4R formula, written with «∀ i < length S», nth and three implications. *)
Definition R_alt (p : GateParams) (e : Env) (u : RawUnit) (V : Unit) : Prop :=
  (forall w, V = UnitW w <-> G_first_flat p e u w) /\
  (forall sk, G_success_alt p e u sk ->
   exists h I, V = UnitOk h I /\
     h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
           (env_c e) (env_t e) /\
     map (fun x => (item_pid x, item_kind x)) I = map (fun s => (pid s, kind s)) (sk_items sk) /\
     forall i, i < length (sk_items sk) -> forall w,
       (forall id ev off len preq,
          nth i (sk_items sk) (SX (mkId 0) 0 []) = SQ id ev off len preq ->
          (item_dec (nth i I (mkItem (mkId 0) KQ (DW malformed_unit))) = DW w <->
           QS_first_flat p e ev off len preq w)) /\
       (forall id qr,
          nth i (sk_items sk) (SX (mkId 0) 0 []) = ST id qr ->
          (item_dec (nth i I (mkItem (mkId 0) KQ (DW malformed_unit))) = DW w <->
           TS_first_flat p e (pay u) I i id qr w)) /\
       (forall id tag body,
          nth i (sk_items sk) (SX (mkId 0) 0 []) = SX id tag body ->
          (item_dec (nth i I (mkItem (mkId 0) KQ (DW malformed_unit))) = DW w <->
           w = unsupported_type))).

(* ---------- 3. Bridges between the two transcriptions ---------- *)
Lemma req_transcription : forall c rv v t,
  citation_req c rv t = rq_of c rv citation None t /\
  translation_req c rv t = rq_of c rv translation None t /\
  display_req c rv v t = rq_of c rv derived_display (Some v) t.
Proof. repeat split. Qed.

Lemma pid_kind_branches : forall id ev off len preq qr tag body,
  pid (SQ id ev off len preq) = id /\ kind (SQ id ev off len preq) = KQ /\
  pid (ST id qr) = id /\ kind (ST id qr) = KT qr /\
  pid (SX id tag body) = id /\ kind (SX id tag body) = KX tag.
Proof. repeat split. Qed.

Lemma perm_pass_row : forall w pi rq w',
  row_pass (permission_row w pi rq) w' <-> perm_pass pi rq /\ w' = w.
Proof.
  intros. cbn. unfold perm_pass, Permitted, Or_, D_, A_. tauto.
Qed.

Lemma perm_fail_row : forall w pi rq why,
  row_fail (permission_row w pi rq) why <-> perm_fail pi rq why.
Proof.
  intros. cbn. unfold perm_fail, Or_, D_, A_, B_. tauto.
Qed.

Lemma perm_pass_iff : forall pi rq, EvalResult pi rq Allow <-> perm_pass pi rq.
Proof. intros. cbn. unfold perm_pass, Permitted, Or_, D_, A_. tauto. Qed.

Lemma perm_fail_iff : forall pi rq why,
  (EvalResult pi rq (Deny Revoked) /\ why = permission_revoked) \/
  (EvalResult pi rq (Deny RuleDenied) /\ why = permission_denied) \/
  (EvalResult pi rq Unknown /\ why = permission_unknown) <-> perm_fail pi rq why.
Proof. intros. cbn. unfold perm_fail, Or_, D_, A_, B_. tauto. Qed.

Lemma N_iff : forall p x off len, NoEndpoint p x off len <-> N_ p x off len.
Proof.
  intros. unfold NoEndpoint, N_, bq, boundary_oracle. cbn [In].
  split; intros (a & H1 & H2); exists a; split; auto; intuition.
Qed.

Lemma U0_iff : forall p x off len, UnknownEndpoint p x off len <-> U0_ p x off len.
Proof.
  intros. unfold UnknownEndpoint, U0_, bq, boundary_oracle. cbn [In].
  split; intros (a & H1 & H2); exists a; split; auto; intuition.
Qed.

Lemma Bind_iff : forall e q tp r,
  Bind e q tp r <-> RecBind_ r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp.
Proof.
  intros. unfold Bind, RecBind, RecBind_. split.
  - intros ((A & B & C & D & E & F & H) & T). injection F as F1 F2. tauto.
  - intros ((A & B & C & D & E & F1 & F2 & H) & T). rewrite F1, F2. tauto.
Qed.

Lemma RecPol_iff : forall s hist r, RecPol s hist r <-> RecPol_ s hist r.
Proof.
  intros. unfold RecPol, RecPol_, historical_req. rewrite cnt_key_count. reflexivity.
Qed.

Lemma SegOK_iff : forall p m q gs, SegOK p m q gs <-> SegOK_ p m q gs.
Proof. intros. reflexivity. Qed.

Lemma G_ok_iff : forall p e u sk, G_ok p e u sk <-> G_success_alt p e u sk.
Proof. intros. reflexivity. Qed.

Ltac rd := cbn [Prefix Pass Fail row_pass row_fail row_at row_count G QS TS SXChain
  keep require_row exclude_row no_row permission_row] in *;
  try unfold CountFailure in *; try unfold AQ2 in *; try unfold AT3 in *.

Ltac norm1 :=
  match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  | H : ?x = _ |- _ => is_var x; (match type of x with PrefixData => subst x end)
  | H : EvalResult _ _ Allow |- _ => apply perm_pass_iff in H
  | H : (EvalResult _ _ (Deny Revoked) /\ _) \/ _ |- _ => apply perm_fail_iff in H
  | H : (_ = 0 /\ _) \/ (2 <= _ /\ _) |- _ => destruct H
  | H : Bind _ _ _ _ |- _ => apply Bind_iff in H
  | H : ~ Bind _ _ _ _ |- _ => rewrite Bind_iff in H
  | H : NoEndpoint _ _ _ _ |- _ => apply N_iff in H
  | H : ~ NoEndpoint _ _ _ _ |- _ => rewrite N_iff in H
  | H : UnknownEndpoint _ _ _ _ |- _ => apply U0_iff in H
  | H : ~ UnknownEndpoint _ _ _ _ |- _ => rewrite U0_iff in H
  | H : RecPol _ _ _ |- _ => apply RecPol_iff in H
  | H : ~ RecPol _ _ _ |- _ => rewrite RecPol_iff in H
  | H : context [key_count] |- _ => rewrite <- cnt_key_count in H
  end.
Ltac norm := repeat (first [norm1 | progress rd]).

(* Search for a disjunct whose atoms are all hypotheses. *)
Ltac sv :=
  first
  [ eassumption
  | reflexivity
  | lia
  | match goal with
    | |- _ /\ _ => split; [sv | sv]
    | |- exists _, _ => eexists; sv
    | |- _ \/ _ => first [left; sv | right; sv]
    end ].

(* Prove a Prefix/Fail goal of the candidate from hypotheses. *)
Ltac sp :=
  rd;
  first
  [ reflexivity
  | eassumption
  | lia
  | match goal with
    | |- _ /\ _ => split; [sp | sp]
    | |- exists _, _ => eexists; sp
    | |- EvalResult _ _ Allow => apply perm_pass_iff; sp
    | |- (EvalResult _ _ (Deny Revoked) /\ _) \/ _ => apply perm_fail_iff; sp
    | |- _ \/ _ => first [left; sp | right; sp]
    | |- Bind _ _ _ _ => apply Bind_iff; split; [sp | sp]
    end ].

Ltac back :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  | H : N_ _ _ _ _ |- _ => apply N_iff in H
  | H : ~ N_ _ _ _ _ |- _ => rewrite <- N_iff in H
  | H : U0_ _ _ _ _ |- _ => apply U0_iff in H
  | H : ~ U0_ _ _ _ _ |- _ => rewrite <- U0_iff in H
  | H : RecPol_ _ _ _ |- _ => apply RecPol_iff in H
  | H : ~ RecPol_ _ _ _ |- _ => rewrite <- RecPol_iff in H
  | H : ~ (RecBind_ _ _ _ _ /\ _) |- _ => rewrite <- Bind_iff in H
  | H : context [cnt] |- _ => rewrite cnt_key_count in H
  end.

Lemma G_first : forall p e u w, First (G p e u) w <-> G_first_flat p e u w.
Proof.
  intros p e u w. unfold First, G_first_flat. split.
  - intros (k & Hk & v & HP & HF). cbn [row_count G] in Hk.
    do 6 (destruct k as [|k]; [norm; sv|]). lia.
  - intros [H|[H|[H|[H|[H|H]]]]]; back.
    + exists 0; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 1; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 2; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 3; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 4; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 5; split; [cbn; lia|]. eexists; split; [sp|sp].
Qed.

Lemma G_full_prefix : forall p e u w,
  Prefix (G p e u) 6 w <-> exists sk, w = GSk sk /\ G_success_alt p e u sk.
Proof.
  intros p e u w. unfold G_success_alt. split.
  - intro HP. norm. eexists; split; [reflexivity|]. sv.
  - intros (sk & -> & H). back. sp.
Qed.

Lemma G_success : forall p e u,
  Success (G p e u) <-> exists sk, G_ok p e u sk.
Proof.
  intros p e u. unfold Success. cbn [row_count G]. split.
  - intros (w & HP). apply G_full_prefix in HP. destruct HP as (sk & _ & H).
    exists sk. apply G_ok_iff. exact H.
  - intros (sk & H). exists (GSk sk). apply G_full_prefix. exists sk.
    split; [reflexivity|]. apply G_ok_iff. exact H.
Qed.

Lemma QS_first : forall p e ev off len preq w,
  First (QS p e ev off len preq) w <-> QS_first_flat p e ev off len preq w.
Proof.
  intros p e ev off len preq w. unfold First, QS_first_flat. split.
  - intros (k & Hk & v & HP & HF). cbn [row_count QS] in Hk.
    do 8 (destruct k as [|k]; [norm; sv|]). lia.
  - intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; back.
    + exists 0; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 1; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 2; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 3; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 4; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 5; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 6; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 7; split; [cbn; lia|]. eexists; split; [sp|sp].
Qed.

Lemma QS_success : forall p e ev off len preq,
  Success (QS p e ev off len preq) <-> exists x, QS_success_alt p e ev off len preq x.
Proof.
  intros p e ev off len preq. unfold Success, QS_success_alt. cbn [row_count QS]. split.
  - intros (w & HP). norm. sv.
  - intros (x & H). back. eexists. sp.
Qed.

Lemma TS_first : forall p e pl I i id qr w,
  First (TS p e pl I i id qr) w <-> TS_first_flat p e pl I i id qr w.
Proof.
  intros p e pl I i id qr w. unfold First, TS_first_flat. split.
  - intros (k & Hk & v & HP & HF). cbn [row_count TS] in Hk.
    do 10 (destruct k as [|k]; [norm; sv|]). lia.
  - intros [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]; back.
    + exists 0; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 1; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 1; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 2; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 3; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 3; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 4; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 5; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 6; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 7; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 8; split; [cbn; lia|]. eexists; split; [sp|sp].
    + exists 9; split; [cbn; lia|]. eexists; split; [sp|sp].
Qed.

Lemma TS_success : forall p e pl I i id qr,
  Success (TS p e pl I i id qr) <-> TS_success_alt p e pl I i id qr.
Proof.
  intros p e pl I i id qr. unfold Success, TS_success_alt. cbn [row_count TS]. split.
  - intros (w & HP). norm. sv.
  - intro H. back. eexists. sp.
Qed.

Lemma SX_first : forall w, First SXChain w <-> w = unsupported_type.
Proof.
  intro w. unfold First. split.
  - intros (k & Hk & v & HP & HF). cbn [row_count SXChain] in Hk.
    destruct k as [|k]; [|lia]. norm. assumption.
  - intros ->. exists 0. split; [cbn; lia|]. exists Start. split; reflexivity.
Qed.

Lemma SX_no_success : ~ Success SXChain.
Proof. intros (w & HP). norm. contradiction. Qed.

(* ---------- 4. R against the second transcription of the formula ---------- *)
Lemma aligned_length : forall (I : list Item) (S : list SItem),
  map (fun x => (item_pid x, item_kind x)) I = map (fun s => (pid s, kind s)) S ->
  length I = length S.
Proof.
  intros I S H. rewrite <- (length_map (fun x => (item_pid x, item_kind x)) I), H.
  apply length_map.
Qed.

Theorem R_equiv : forall p e u V, R p e u V <-> R_alt p e u V.
Proof.
  intros p e u V. unfold R, R_alt, UnitObservation. split.
  - intros [R1 R2]. split.
    + intro w. rewrite R1. apply G_first.
    + intros sk Hs. apply G_ok_iff in Hs.
      destruct (R2 sk Hs) as (h & I & HV & Hh & Hmap & Hpos).
      exists h, I. split; [exact HV|]. split; [exact Hh|]. split; [exact Hmap|].
      intros i Hi w.
      destruct (nth_error (sk_items sk) i) as [s|] eqn:Es;
        [|apply nth_error_None in Es; lia].
      destruct (Hpos i s Es) as (x & Ex & Hobs).
      rewrite (nth_error_nth _ _ _ Es), (nth_error_nth _ _ _ Ex).
      unfold ItemObservation in Hobs.
      destruct s as [id0 ev0 off0 len0 preq0|id0 qr0|id0 tag0 body0];
        cbn [ItemChain] in Hobs; refine (conj _ (conj _ _)); intros; try discriminate.
      * match goal with H : SQ _ _ _ _ _ = SQ _ _ _ _ _ |- _ =>
          injection H as <- <- <- <- <- end.
        rewrite Hobs. apply QS_first.
      * match goal with H : ST _ _ = ST _ _ |- _ => injection H as <- <- end.
        rewrite Hobs. apply TS_first.
      * rewrite Hobs. apply SX_first.
  - intros [R1 R2]. split.
    + intro w. rewrite G_first. apply R1.
    + intros sk Hs. apply G_ok_iff in Hs.
      destruct (R2 sk Hs) as (h & I & HV & Hh & Hmap & Hpos).
      exists h, I. split; [exact HV|]. split; [exact Hh|]. split; [exact Hmap|].
      intros i s Es.
      assert (Hi : i < length (sk_items sk)) by (apply nth_error_Some; congruence).
      pose proof (aligned_length _ _ Hmap) as Hlen.
      destruct (nth_error I i) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
      exists x. split; [reflexivity|]. intro w.
      destruct (Hpos i Hi w) as (HQ & HT & HX).
      rewrite (nth_error_nth _ _ _ Es), (nth_error_nth _ _ _ Ex) in *.
      unfold ItemObservation.
      destruct s as [id0 ev0 off0 len0 preq0|id0 qr0|id0 tag0 body0]; cbn [ItemChain].
      * rewrite QS_first. apply (HQ _ _ _ _ _ eq_refl).
      * rewrite TS_first. apply (HT _ _ eq_refl).
      * rewrite SX_first. apply (HX _ _ _ eq_refl).
Qed.

(* ---------- 5. Order on the conflict rows of T4R ---------- *)
Lemma conflict_G2_G3 : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  ~ WF_K (gp_scheme p) (gp_gbw p) (env_m e) ->
  ~ WF_Policy (gp_scheme p) (env_policy e) ->
  (forall w, First (G p e u) w <-> w = invalid_snapshot) /\
  ~ R p e u (UnitW invalid_policy).
Proof.
  intros p e u sk D NK NP.
  assert (F : forall w, First (G p e u) w <-> w = invalid_snapshot).
  { intro w. rewrite G_first. unfold G_first_flat. split.
    - intros [[D' _]|[(s & _ & _ & ->)|[(s & _ & K & _)|[(s & _ & K & _)|
        [(s & _ & K & _)|(s & _ & K & _)]]]]]; [congruence|reflexivity|tauto..].
    - intros ->. right; left. exists sk. auto. }
  split; [exact F|]. intros [R1 _].
  assert (H : First (G p e u) invalid_policy) by (apply R1; reflexivity).
  apply F in H. discriminate.
Qed.

(* QS2 before QS5: a zero length is bad_span whatever the citation right. *)
Lemma conflict_QS2_QS5 : forall p e ev off preq x,
  Ent (env_m e) ev x -> ~ RevE (env_policy e) ev (env_t e) ->
  forall w, First (QS p e ev off 0 preq) w <-> w = bad_span.
Proof.
  intros p e ev off preq x E NR w. rewrite QS_first. unfold QS_first_flat. split.
  - intros [[N _]|[(y & _ & RV & _)|[(y & _ & _ & _ & ->)|
      [(y & _ & _ & L & _)|[(y & _ & _ & L & _)|[(y & _ & _ & L & _)|
      [(y & _ & _ & L & _)|(y & _ & _ & L & _)]]]]]]];
      [exfalso; eauto|contradiction|reflexivity|lia..].
  - intros ->. right; right; left. exists x. auto.
Qed.

Lemma N_endpoints : forall p x off len,
  (bq p x off = None /\ bq p x (off + len) = Some false) \/
  (bq p x off = Some false /\ bq p x (off + len) = None) -> N_ p x off len.
Proof.
  intros p x off len [[_ H]|[H _]]; [exists (off + len)|exists off]; auto.
Qed.

(* QS3a before QS3b: No and Unk at the two ends in either order. *)
Lemma conflict_QS3 : forall p e ev off len preq x,
  (forall y, Ent (env_m e) ev y -> y = x) -> Ent (env_m e) ev x ->
  ~ RevE (env_policy e) ev (env_t e) -> 1 <= len -> off + len <= length (txt x) ->
  ((bq p x off = None /\ ~ In (base x + off) (att x) /\ bq p x (off + len) = Some false) \/
   (bq p x off = Some false /\ bq p x (off + len) = None /\
    ~ In (base x + (off + len)) (att x))) ->
  forall w, First (QS p e ev off len preq) w <-> w = bad_span.
Proof.
  intros p e ev off len preq x U E NR L1 L2 B w.
  assert (N : N_ p x off len) by (apply N_endpoints; tauto).
  rewrite QS_first. unfold QS_first_flat. split.
  - intros [[NE _]|[(y & _ & RV & _)|[(y & _ & _ & _ & ->)|
      [(y & _ & _ & _ & _ & _ & ->)|[(y & Ey & _ & _ & _ & NN & _)|
      [(y & Ey & _ & _ & _ & NN & _)|[(y & Ey & _ & _ & _ & NN & _)|
      (y & Ey & _ & _ & _ & NN & _)]]]]]]];
      try (apply U in Ey; subst y; contradiction);
      [exfalso; eauto|contradiction|reflexivity|reflexivity].
  - intros ->. right; right; right; left. exists x. auto 10.
Qed.

(* Control for QS3b: Unk at both ends and no No gives unverified_boundary. *)
Lemma control_QS3b : forall p e ev off len preq x,
  (forall y, Ent (env_m e) ev y -> y = x) -> Ent (env_m e) ev x ->
  ~ RevE (env_policy e) ev (env_t e) -> 1 <= len -> off + len <= length (txt x) ->
  bq p x off = None -> ~ In (base x + off) (att x) -> bq p x (off + len) = None ->
  forall w, First (QS p e ev off len preq) w <-> w = unverified_boundary.
Proof.
  intros p e ev off len preq x U E NR L1 L2 B0 A0 B1 w.
  assert (NN : ~ N_ p x off len)
    by (intros (a & [->| ->] & H); congruence).
  assert (U0 : U0_ p x off len) by (exists off; auto).
  rewrite QS_first. unfold QS_first_flat. split.
  - intros [[NE _]|[(y & _ & RV & _)|[(y & Ey & _ & LL & _)|
      [(y & Ey & _ & _ & _ & N & _)|[(y & _ & _ & _ & _ & _ & _ & ->)|
      [(y & Ey & _ & _ & _ & _ & NU & _)|[(y & Ey & _ & _ & _ & _ & NU & _)|
      (y & Ey & _ & _ & _ & _ & NU & _)]]]]]]];
      try (apply U in Ey; subst y; contradiction);
      [exfalso; eauto|contradiction| |reflexivity].
    destruct LL as [LL|LL]; [lia|].
    apply U in Ey. subst y. lia.
  - intros ->. right; right; right; right; left. exists x. auto 10.
Qed.

(* TS2 before TS3: with an admitted basis and no payload row the code is
   missing_payload; TS3 has no bytes to decode. *)
Lemma conflict_TS2 : forall p e pl I i id qr j q,
  Basis_ I i qr j q -> cnt fst id pl = 0 ->
  forall w, First (TS p e pl I i id qr) w <-> w = missing_payload.
Proof.
  intros p e pl I i id qr j q Bs C w. rewrite TS_first. unfold TS_first_flat. split.
  - intros [[NB _]|[(j' & q' & _ & _ & ->)|[(j' & q' & _ & L & _)|H]]];
      [exfalso; eauto|reflexivity|lia|].
    repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end;
      destruct H as (? & ? & H); repeat (destruct H as (? & H)); lia.
  - intros ->. right; left. exists j, q. auto.
Qed.

Lemma cnt_single_pay : forall (id : PropId) (b : Bytes), cnt fst id [(id, b)] = 1.
Proof. intros. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma cnt_single_rec : forall r k, rec_id r = k -> cnt rec_id k [r] = 1.
Proof. intros r k <-. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma perm_unknown_fail : forall pi rq w,
  EvalResult pi rq Unknown -> (perm_fail pi rq w <-> w = permission_unknown).
Proof.
  intros pi rq w H. cbn in H. unfold perm_fail, Or_, D_, A_, B_.
  split; [intros [[[?|?] ->]|[[? [? ->]]|?]]; tauto|intros ->; tauto].
Qed.
Lemma perm_unknown_no_pass : forall pi rq,
  EvalResult pi rq Unknown -> ~ perm_pass pi rq.
Proof. intros pi rq H. cbn in H. unfold perm_pass, Or_, D_, A_. tauto. Qed.
Lemma perm_denied_fail : forall pi rq w,
  EvalResult pi rq (Deny RuleDenied) -> (perm_fail pi rq w <-> w = permission_denied).
Proof.
  intros pi rq w H. cbn in H. unfold perm_fail, Or_, D_, A_, B_.
  split; [intros [[[?|?] ->]|[[? [? ->]]|?]]; tauto|intros ->; tauto].
Qed.
Lemma perm_allow_no_fail : forall pi rq w,
  EvalResult pi rq Allow -> ~ perm_fail pi rq w.
Proof.
  intros pi rq w H. cbn in H. unfold Permitted in H. unfold perm_fail, Or_, D_, A_, B_.
  tauto.
Qed.

(* TS8a before TS8b, two cells of the T4R matrix with different codes. *)
Lemma conflict_TS8 : forall p e I i id qr j q b tp r gs,
  (forall j' q', Basis_ I i qr j' q' -> j' = j /\ q' = q) -> Basis_ I i qr j q ->
  gp_dec_tp p b = Some tp -> env_o e = [r] -> rec_id r = tp_proc tp ->
  RecBind_ r (env_c e) q (env_t e) -> rec_tlang r = tp_tlang tp ->
  RecPol_ (gp_scheme p) (env_h e) r -> gp_parseT p (rec_resp r) = Some gs ->
  SegOK_ p (env_m e) q gs ->
  forall dT code,
  (dT = Unknown /\ code = permission_unknown) \/ (dT = Allow /\ code = permission_denied) ->
  EvalResult (env_policy e) (rq_of (env_c e) (q_rev q) translation None (env_t e)) dT ->
  EvalResult (env_policy e)
    (rq_of (env_c e) (q_rev q) derived_display (Some (rec_prov r)) (env_t e))
    (Deny RuleDenied) ->
  forall w, First (TS p e [(id, b)] I i id qr) w <-> w = code.
Proof.
  intros p e I i id qr j q b tp r gs UB Bs Dc Ho Hr Hb Ht Hp Hg Hs dT code HdT ET ED w.
  pose proof (cnt_single_pay id b) as Cp. pose proof (cnt_single_rec r _ Hr) as Cr.
  rewrite TS_first. unfold TS_first_flat. rewrite Ho in *.
  destruct HdT as [[-> ->]|[-> ->]]; split.
  - intro H;
    repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end;
    repeat match goal with
    | H : exists _, _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat match goal with
    | H : Basis_ _ _ _ ?j' ?q' |- _ =>
        let E := fresh in let E' := fresh in
        pose proof (UB _ _ H) as [E E']; subst j' q'; clear H
    | H : In (_, ?b') [(_, b)] |- _ =>
        let E := fresh in let E2 := fresh in
        destruct H as [E|[]]; injection E as E2; subst b'
    | H : In ?r' [r] |- _ =>
        let E := fresh in destruct H as [E|[]]; subst r'
    | H : gp_dec_tp p b = Some ?tp' |- _ =>
        let E := fresh in rewrite Dc in H; injection H as E; subst tp'
    | H : gp_parseT p (rec_resp r) = Some ?gs' |- _ =>
        let E := fresh in rewrite Hg in H; injection H as E; subst gs'
    end;
    try lia; try congruence; try (exfalso; eauto; tauto).
    + apply (perm_unknown_fail _ _ _ ET). assumption.
    + exfalso. eapply perm_unknown_no_pass; eassumption.
  - intros ->. do 10 right; left. exists j, q, b, tp, r, gs.
    repeat match goal with |- _ /\ _ => split end;
      first [assumption | (left; reflexivity) | (apply perm_unknown_fail; auto)].
  - intro H;
    repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end;
    repeat match goal with
    | H : exists _, _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat match goal with
    | H : Basis_ _ _ _ ?j' ?q' |- _ =>
        let E := fresh in let E' := fresh in
        pose proof (UB _ _ H) as [E E']; subst j' q'; clear H
    | H : In (_, ?b') [(_, b)] |- _ =>
        let E := fresh in let E2 := fresh in
        destruct H as [E|[]]; injection E as E2; subst b'
    | H : In ?r' [r] |- _ =>
        let E := fresh in destruct H as [E|[]]; subst r'
    | H : gp_dec_tp p b = Some ?tp' |- _ =>
        let E := fresh in rewrite Dc in H; injection H as E; subst tp'
    | H : gp_parseT p (rec_resp r) = Some ?gs' |- _ =>
        let E := fresh in rewrite Hg in H; injection H as E; subst gs'
    end;
    try lia; try congruence; try (exfalso; eauto; tauto).
    + exfalso. eapply perm_allow_no_fail; eassumption.
    + apply (perm_denied_fail _ _ _ ED). assumption.
  - intros ->. do 11 right. exists j, q, b, tp, r, gs.
    repeat match goal with |- _ /\ _ => split end;
      first [assumption | (left; reflexivity) | (apply perm_pass_iff; exact ET)
            | (apply perm_denied_fail; auto)].
Qed.

(* ---------- 6. Reading discipline ---------- *)
Lemma G_reads : forall p e e' u u',
  sb u = sb u' -> env_m e = env_m e' -> env_policy e = env_policy e' ->
  env_c e = env_c e' -> env_t e = env_t e' -> G p e u = G p e' u'.
Proof.
  intros p e e' u u' Hs Hm Hp Hc Ht. unfold G. rewrite Hs, Hm, Hp, Hc, Ht. reflexivity.
Qed.

Lemma TS_reads_earlier : forall p e pl I I' i id qr,
  (forall j, j < i -> nth_error I j = nth_error I' j) ->
  (forall w, First (TS p e pl I i id qr) w <-> First (TS p e pl I' i id qr) w) /\
  (Success (TS p e pl I i id qr) <-> Success (TS p e pl I' i id qr)).
Proof.
  intros p e pl I I' i id qr H.
  assert (B : forall j q, Basis_ I i qr j q <-> Basis_ I' i qr j q).
  { intros j q. unfold Basis_. split; intros [Hj Hn]; split; auto.
    - rewrite <- H; auto.
    - rewrite H; auto. }
  split.
  - intro w. rewrite !TS_first. unfold TS_first_flat. setoid_rewrite B. reflexivity.
  - rewrite !TS_success. unfold TS_success_alt. setoid_rewrite B. reflexivity.
Qed.

(* ---------- 7. Domain notes ---------- *)
(* (a) Without K1 the QS chain has two first failures: uniqueness of the
   code for QS holds only in the domain of the second part of R, where G2
   gives K1 (T4R: «При G единственность записи … следует из K1»). *)
Definition p_none : GateParams :=
  mkGateParams (mkScheme 32) 4 (fun _ _ _ _ => None)
    (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => mkId 0).
Definition x_short : Entry := mkEntry (mkId 1) (mkId 2) None (mkId 3) 0 [] [] [] [] (mkId 4).
Definition x_long : Entry := mkEntry (mkId 1) (mkId 2) None (mkId 3) 0 [65] [] [] [] (mkId 4).
Definition e_dup : Env :=
  mkEnv (mkManifest 0 [x_short; x_long] []) (mkPolicy (mkId 5) 0 10 [] [] [] [] [] [])
    [] [] (mkContext (mkId 0) (mkId 0) (mkId 0) (mkId 0) None) 0.

Example qs_needs_K1 :
  First (QS p_none e_dup (mkId 1) 0 1 None) bad_span /\
  First (QS p_none e_dup (mkId 1) 0 1 None) unverified_boundary /\
  ~ K1 (env_m e_dup).
Proof.
  assert (NR : ~ RevE (env_policy e_dup) (mkId 1) (env_t e_dup))
    by (intros (th & [] & _)).
  split; [|split].
  - apply QS_first. right; right; left. exists x_short.
    split; [split; [left; reflexivity|reflexivity]|]. split; [exact NR|].
    split; [right; cbn; lia|reflexivity].
  - apply QS_first. right; right; right; right; left. exists x_long.
    split; [split; [right; left; reflexivity|reflexivity]|]. split; [exact NR|].
    split; [cbn; lia|]. split; [cbn; lia|].
    split; [intros (a & _ & H); discriminate|].
    split; [exists 0; split; [left; reflexivity|]; split; [reflexivity|]; cbn; tauto|].
    reflexivity.
  - intros [ND _]. inversion ND as [|? ? NI _]. apply NI. left. reflexivity.
Qed.

(* (b) R observes only DW: two decisions without DW are indistinguishable
   for every chain. The constructor and the value of a successful decision
   are left to T4 and T4c (W13_STATUS, «Значения успешных DQ и DT …»). *)
Lemma observation_ignores_success_value : forall C d d',
  (forall w, d <> DW w) -> (forall w, d' <> DW w) ->
  ItemObservation C d <-> ItemObservation C d'.
Proof.
  intros C d d' H H'. unfold ItemObservation. split; intros O w; split; intro E.
  - exfalso. exact (H' w E).
  - apply O in E. exfalso. exact (H w E).
  - exfalso. exact (H w E).
  - apply O in E. exfalso. exact (H' w E).
Qed.

(* ---------- Assumptions ---------- *)
Print Assumptions cnt_key_count.
Print Assumptions perm_pass_row.
Print Assumptions perm_fail_row.
Print Assumptions perm_pass_iff.
Print Assumptions perm_fail_iff.
Print Assumptions N_iff.
Print Assumptions U0_iff.
Print Assumptions Bind_iff.
Print Assumptions RecPol_iff.
Print Assumptions G_first.
Print Assumptions G_full_prefix.
Print Assumptions G_success.
Print Assumptions QS_first.
Print Assumptions QS_success.
Print Assumptions TS_first.
Print Assumptions TS_success.
Print Assumptions SX_first.
Print Assumptions SX_no_success.
Print Assumptions R_equiv.
Print Assumptions conflict_G2_G3.
Print Assumptions conflict_QS2_QS5.
Print Assumptions conflict_QS3.
Print Assumptions control_QS3b.
Print Assumptions conflict_TS2.
Print Assumptions conflict_TS8.
Print Assumptions G_reads.
Print Assumptions TS_reads_earlier.
Print Assumptions qs_needs_K1.
Print Assumptions observation_ignores_success_value.

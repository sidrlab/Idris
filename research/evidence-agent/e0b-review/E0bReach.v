(* Which registries an issuer can publish, which of them a device accepts and what NV_b of ../E0B.md
   says about them: addresses, signed rows, S8 for the issuer and for the device, the histories by S7
   and S8. No gate is imported. They check the formulas of the specification and are not a result of
   W9. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec CodecSpec
  E0bReview E0bGate E0bCodec CheckAuthority.
Import ListNotations.

(* ---------- Addresses and the signed object ---------- *)
Section Address.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat).
Definition digestB (m : LabelB) (v : LabelTyB m) : nat := be_value (Hash (objB s n m v)).
Definition report_id (c : ReportCore) : ReportId := mkId (digestB LReport c).
Definition key_id (pk : Bytes) : KeyId := mkId (digestB LKey pk).
(* A signature stands over the object of the body. *)
Definition body_obj (b : Body) : Bytes := match b with
  | BodyR c => objB s n LReport c | BodyE c => objB s n LEvent c end.
Definition EncBody (b : Body) : Prop := match b with
  | BodyR c => Enc (fReportCore s) c | BodyE c => Enc (fEventCore s) c end.

(* ---------- Signed rows ---------- *)
Variable p : ReviewParams.
Definition SignedR (rp : Report) : Prop := let c := rep_core rp in
  Enc (fReport s) rp /\ repid rp = report_id c /\
  rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true.
Definition SignedE (e : Event) : Prop := let c := ev_core e in
  Enc (fEvent s) e /\ rv_sig_ok p (ec_key c) (BodyE c) (ev_sig e) = true.
(* Acc(cc,t). *)
Definition SignedAccept (cc : CC) (t : Time) (a : Report) : Prop := let c := rep_core a in
  SignedR a /\ rc_claim c = rv_claim p cc /\ rc_verdict c = Accept /\
  rc_iss c < rc_exp c /\ t < rc_exp c.

(* ---------- S8 for the issuer: the row x joins the registry g issued to pi ---------- *)
(* Trusted without the language. *)
Definition Authorized (pi : Policy) (g : Registry) (L : list AuthEntry) who pr k (w : Time) : Prop :=
  exists a, grants L who pr k = [a] /\ auth_from a <= w < auth_until a /\ ~ RevK pi g k.
Definition Joins (pi : Policy) (g : Registry) (x : Row) : Prop :=
  (forall y, In y (reg_rows g) -> row_w y <= row_w x) /\
  match x with
  | RowR w rp => let c := rep_core rp in
      rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true /\
      (forall w' rp', In (RowR w' rp') (reg_rows g) -> rep_core rp' <> c) /\
      repid rp = report_id c /\
      Authorized pi g (auth pi) (rc_reviewer c) (rc_proto c) (rc_key c) w /\
      (rc_verdict c = Accept -> rc_iss c <= w < rc_exp c)
  | RowE w e => let c := ev_core e in
      rv_sig_ok p (ec_key c) (BodyE c) (ev_sig e) = true /\
      (forall w' e', In (RowE w' e') (reg_rows g) -> ev_core e' <> c) /\
      exists w0 rp, In (RowR w0 rp) (reg_rows g) /\ repid rp = ec_target c /\
        (exists L, Right pi g e rp L /\
           Authorized pi g L (ec_actor c) (rc_proto (rep_core rp)) (ec_key c) w) /\
        match ec_act c with
        | Withdraw => True
        | Supersede new => new <> ec_target c /\ exists w1 r, In (RowR w1 r) (reg_rows g) /\
            repid r = new /\ rc_claim (rep_core r) = rc_claim (rep_core rp) /\
            (rc_verdict (rep_core r) = Accept -> w < rc_exp (rep_core r))
        end
  end.
Definition with_row (g : Registry) (x : Row) : Registry :=
  mkRegistry (reg_ppid g) (reg_editors g) (reg_rows g ++ [x]).
(* The pairs an issuer reaches from a registry without rows by S7 and S8. *)
Inductive Published : Policy -> Registry -> Prop :=
| no_rows pi g : reg_ppid g = policy_id pi -> reg_rows g = [] -> Published pi g
| next_row pi g x : Published pi g -> Joins pi g x -> Published pi (with_row g x)
| next_lists pi g pi' g' A1 A2 E1 E2 : Published pi g ->
    reg_ppid g' = policy_id pi' -> reg_rows g' = reg_rows g ->
    auth pi' = A1 ++ A2 -> reg_editors g' = E1 ++ E2 ->
    Extends (reg_rows g) (auth pi) A1 A2 -> Extends (reg_rows g) (reg_editors g) E1 E2 ->
    NewTriples A1 A2 -> NewTriples E1 E2 -> Published pi' g'.

(* What S8 asks of a pair on a device that has no earlier one: the registry was issued to this policy,
   the address and the signature of every row are right. *)
Definition RowOk (x : Row) : Prop := match x with
  | RowR _ rp => let c := rep_core rp in
      repid rp = report_id c /\ rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true
  | RowE _ e => let c := ev_core e in rv_sig_ok p (ec_key c) (BodyE c) (ev_sig e) = true end.
Theorem published_is_received pi g : Published pi g ->
  (reg_ppid g = policy_id pi /\ forall x, In x (reg_rows g) -> RowOk x) /\
  forall w rp, In (RowR w rp) (reg_rows g) -> rc_verdict (rep_core rp) = Accept ->
    rc_iss (rep_core rp) <= w < rc_exp (rep_core rp).
Proof.
  induction 1 as [pi g P E|pi g x _ [[P IH] Ac] J|pi g pi' g' A1 A2 E1 E2 _ [[_ IH] Ac] P R _ _ _ _ _ _].
  - rewrite E. split; [split; [exact P|now intros ? []]|now intros ? ? []].
  - split; [split; [exact P|]|]; cbn [with_row reg_rows].
    + intros y I. apply in_app_or in I. destruct I as [I|[<-|[]]]; [now apply IH|].
      destruct x as [w rp|w e], J as [_ [Ok J]]; [split; [apply J|exact Ok]|exact Ok].
    + intros w rp I. apply in_app_or in I. destruct I as [I|[->|[]]]; [now apply Ac|]. apply J.
  - rewrite R. split; [split; [exact P|exact IH]|exact Ac].
Qed.
(* What S8 asks of the pair (pi', g') on a device that has accepted (pi, g). *)
Definition ReceivedAfter (pi : Policy) (g : Registry) (pi' : Policy) (g' : Registry) : Prop :=
  (reg_ppid g' = policy_id pi' /\ forall x, In x (reg_rows g') -> RowOk x) /\
  (exists new, reg_rows g' = reg_rows g ++ new) /\
  (exists A1 A2, auth pi' = A1 ++ A2 /\ Extends (reg_rows g) (auth pi) A1 A2 /\ NewTriples A1 A2) /\
  (exists E1 E2, reg_editors g' = E1 ++ E2 /\ Extends (reg_rows g) (reg_editors g) E1 E2 /\
     NewTriples E1 E2).
(* The pairs an issuer reaches from (pi, g). *)
Inductive Later (pi : Policy) (g : Registry) : Policy -> Registry -> Prop :=
| the_same : Later pi g pi g
| later_row pi' g' x : Later pi g pi' g' -> Joins pi' g' x -> Later pi g pi' (with_row g' x)
| later_lists pi' g' pi2 g2 A1 A2 E1 E2 : Later pi g pi' g' ->
    reg_ppid g2 = policy_id pi2 -> reg_rows g2 = reg_rows g' ->
    auth pi2 = A1 ++ A2 -> reg_editors g2 = E1 ++ E2 ->
    Extends (reg_rows g') (auth pi') A1 A2 -> Extends (reg_rows g') (reg_editors g') E1 E2 ->
    NewTriples A1 A2 -> NewTriples E1 E2 -> Later pi g pi2 g2.
Lemma published_later pi g pi' g' : Published pi g -> Later pi g pi' g' -> Published pi' g'.
Proof.
  intros P. induction 1 as [|pi' g' x _ IH J|pi' g' pi2 g2 A1 A2 E1 E2 _ IH]; [exact P| |].
  - now apply next_row.
  - now apply (next_lists pi' g' pi2 g2 A1 A2 E1 E2).
Qed.
Lemma no_change rows L : Extends rows L L [] /\ NewTriples L [].
Proof.
  split; split; try easy; [|constructor]. induction L as [|a L IH]; constructor; [|exact IH].
  split; [now repeat split|]. do 2 (split; [reflexivity|]). split; now left.
Qed.
Theorem later_pair_is_received pi g pi' g' : Published pi g -> Later pi g pi' g' ->
  ReceivedAfter pi g pi' g'.
Proof.
  intros P H. split; [exact (proj1 (published_is_received _ _ (published_later _ _ _ _ P H)))|].
  clear P. induction H as [|pi' g' x _ (R & A & E) _|pi' g' pi2 g2 A1 A2 E1 E2 _ IH _ Rw Q Q' Sa Se Na Ne].
  - split; [exists []; symmetry; apply app_nil_r|].
    split; [exists (auth pi), []|exists (reg_editors g), []]; rewrite app_nil_r;
      (split; [reflexivity|apply no_change]).
  - split; [|now split]. destruct R as [new R]. exists (new ++ [x]). cbn [with_row reg_rows].
    now rewrite R, app_assoc.
  - destruct IH as ([new R] & A & E). split; [exists new; now rewrite Rw|].
    assert (incl (reg_rows g) (reg_rows g')) as I by (rewrite R; apply incl_appl, incl_refl).
    split.
    + destruct A as (B1 & B2 & B & Sb & Nb). rewrite B in Sa.
      destruct (S7_composes _ _ _ _ _ _ _ I Sb Nb Sa Na) as (N1 & N2 & C & S & N).
      exists N1, N2. now rewrite Q, C.
    + destruct E as (B1 & B2 & B & Sb & Nb). rewrite B in Se.
      destruct (S7_composes _ _ _ _ _ _ _ I Sb Nb Se Ne) as (N1 & N2 & C & S & N).
      exists N1, N2. now rewrite Q', C.
Qed.
(* The way back is refused unless the rows and the lists are the same. *)
Theorem no_way_back pi g pi' g' : ReceivedAfter pi g pi' g' -> ReceivedAfter pi' g' pi g ->
  reg_rows g' = reg_rows g /\ auth pi' = auth pi /\ reg_editors g' = reg_editors g.
Proof.
  intros (_ & [x R] & (A1 & A2 & A & Sa & _) & (E1 & E2 & E & Se & _))
    (_ & [y R'] & (B1 & B2 & B & Sb & _) & (F1 & F2 & F & Sf & _)). split; [|split].
  - pose proof (f_equal (@length Row) R) as L. pose proof (f_equal (@length Row) R') as L'.
    rewrite length_app in L, L'. destruct x; [now rewrite R, app_nil_r|cbn [length] in L; lia].
  - rewrite A in *. now apply (S7_no_way_back _ _ _ _ _ _ _ Sa Sb).
  - rewrite E in *. now apply (S7_no_way_back _ _ _ _ _ _ _ Se Sf).
Qed.
End Address.

(* Π′ is Π with another pid and another list of authorities. *)
Definition reissue (pi : Policy) (id : PolicyId) (L : list AuthEntry) : Policy :=
  mkPolicy id (iss pi) (ttl pi) (rules pi) (rvb pi) (rvo pi) (rve pi) (rva pi) L.
Definition with_policy (e : Env) (pi : Policy) : Env :=
  mkEnv (env_m e) pi (env_h e) (env_o e) (env_c e) (env_t e).
(* The decision at the place i of a unit. *)
Definition at_b (U : UnitB) (i : nat) : option DecisionB := match U with
  | UnitOkB _ l => option_map ib_dec (nth_error l i) | UnitWB _ => None end.

Print Assumptions published_is_received.
Print Assumptions later_pair_is_received.
Print Assumptions no_way_back.

(* W13, T4r. Translation through TS5b, A1-r5 §§7–8, 9.2, 10.3–4. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types W2Types InputSpec PepSpec AdmissibleA
  FirstFailureSpec FirstFailurePrefix FirstFailureRows FirstFailureG
  InputAlg InputRefl PepAlg PepRefl PolicyRefl GateA GateAComplete T5View T5Admissible.

(* G8 and TS1. Recover the slot and the lookup from the same QR.
   AT1 includes j < i. G6 and alignment make both j and q unique. *)
Lemma G8_TS1 : forall p e u sk h items i id qr,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  let planned := map (plan_item p (env_m e) (env_policy e) (env_c e) (env_t e))
    (sk_items sk) in
  let qs := flat_map qr_row planned in
  nth_error items i = Some (mkItem id (KT qr) (admitT p e (pay u) qs id qr)) /\
  match find_basis qr qs with
  | Some q => exists j, AT1 items i j qr q /\
      forall j' q', AT1 items i j' qr q' -> j = j' /\ q = q'
  | None => ~ (exists j q, AT1 items i j qr q)
  end.
Proof.
  intros p e u sk h items i id qr OK OUT POS planned qs.
  destruct OK as [D A]. split.
  - rewrite (gate_items p e u sk h items D A OUT), !nth_error_map, POS. reflexivity.
  - assert (B : forall q, find_basis qr qs = Some q <-> exists j, AT1 items i j qr q).
    { intro q. exact (T4c_basis p e u sk h items i id qr q D A OUT POS). }
    destruct (find_basis qr qs) as [q|].
    + destruct (proj1 (B q) eq_refl) as [j AT].
      destruct (G_output p e u sk (conj D A)) as (h' & xs & E & _ & _ & _ & ND).
      rewrite OUT in E. injection E as _ <-.
      exists j. split; [exact AT|]. intros j' q' AT'.
      exact (basis_unique items i qr j q j' q' ND AT AT').
    + intros (j & q & AT). discriminate (proj2 (B q) (ex_intro _ j AT)).
Qed.

(* Carry just the reached prefix. A failure fixes its row, input and code. *)
Local Ltac advance_T P v :=
  lazymatch type of P with
  | Prefix ?C ?k ?w =>
      let H := fresh "next" in
      assert (H : Prefix C (S k) v);
      [ apply (prefix_step C k w); [cbn [row_count TS]; lia|exact P|]
      | clear P; rename H into P ]
  end.

Local Ltac stop_T P code :=
  lazymatch type of P with
  | Prefix ?C ?k ?w =>
      left; exists k, w, code; split; [lia|split; [exact P|split]]
  end.

(* Either the actual decision is the failure of one of the first six
   rows, or the very record passed to finishT has passed TS5a and TS5b.
   No condition on the response, segmentation or release rights. *)
Theorem T4r_T_prefix : forall p e u sk h items i id qr,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  let C := TS p e (pay u) items i id qr in
  exists d, nth_error items i = Some (mkItem id (KT qr) d) /\
    ((exists k w why, k < 6 /\ Prefix C k w /\ Fail C k w why /\ d = DW why) \/
     (exists j q b tp r, Prefix C 6 (TRecord j q b tp r) /\
        d = finishT p e id qr q tp r)).
Proof.
  intros p e u sk h items i id qr OK OUT POS. cbn zeta.
  destruct (G8_TS1 p e u sk h items i id qr OK OUT POS) as [SLOT BASIS].
  eexists. split; [exact SLOT|].
  assert (P : Prefix (TS p e (pay u) items i id qr) 0 Start) by reflexivity.
  unfold admitT.
  (* TS1. No payload premise, even when the referenced SQ was withheld. *)
  destruct (find_basis qr _) as [q|].
  2: { stop_T P missing_basis; [now split|reflexivity]. }
  destruct BASIS as (j & AT & _).
  advance_T P (TBasis j q). { now exists j, q. }
  (* TS2. Length counts occurrences, including exact copies. *)
  assert (N : length (payload_rows id (pay u)) = key_count fst id (pay u))
    by apply select_key_count.
  destruct (payload_rows id (pay u)) as [|[key b] [|other rest]] eqn:PAY.
  { stop_T P missing_payload; [left; now split|reflexivity]. }
  2: { stop_T P ambiguous_payload; [|reflexivity].
       right. split; [rewrite <- N; cbn; lia|reflexivity]. }
  apply L10_4_payload in PAY as (ONE & IN & KEY). cbn [fst] in KEY. subst key.
  advance_T P (TBytes j q b). { split; [exact ONE|now exists b]. }
  (* TS3. Only the singleton branch supplies b. *)
  destruct (gp_dec_tp p b) as [tp|] eqn:DEC.
  2: { stop_T P malformed_payload; [now split|reflexivity]. }
  advance_T P (TPayload j q b tp). { now exists tp. }
  (* TS4. Count records in O by the decoded tp.proc. *)
  assert (L : length (record_rows (tp_proc tp) (env_o e)) =
              key_count rec_id (tp_proc tp) (env_o e)) by apply select_key_count.
  destruct (record_rows (tp_proc tp) (env_o e)) as [|r [|other rest]] eqn:REC.
  { stop_T P missing_record; [left; now split|reflexivity]. }
  2: { stop_T P ambiguous_record; [|reflexivity].
       right. split; [rewrite <- L; cbn; lia|reflexivity]. }
  apply L10_4_record in REC.
  advance_T P (TRecord j q b tp r). { now exists r. }
  (* TS5a. Binding and language take precedence over any history error. *)
  destruct (rec_matchb r (env_c e) q (env_t e) tp) eqn:M.
  2: { stop_T P record_mismatch.
       - split; [now apply (false_ref _ _ (L8_1_match _ _ _ _ _))|reflexivity].
       - unfold finishT. now rewrite M. }
  advance_T P (TRecord j q b tp r). { split; [now apply L8_1_match|reflexivity]. }
  (* TS5b. RecPol uses H, including WF_Policy on the unique historical
     policy and external_model at rec_top r with Some (rec_prov r). *)
  destruct (rec_polb (gp_scheme p) (env_h e) r) eqn:HIST.
  2: { stop_T P invalid_record.
       - split; [now apply (false_ref _ _ (L8_1_pol _ _ _))|reflexivity].
       - unfold finishT. now rewrite M, HIST. }
  advance_T P (TRecord j q b tp r). { split; [now apply L8_1_pol|reflexivity]. }
  right. now exists j, q, b, tp, r.
Qed.

(* The input to TS6 is precisely AT1–AT4, with no use of a successful
   translation. In particular the same q, tp and r serve both TS5 rows. *)
Lemma TS5_prefix : forall p e payload items i id qr j q b tp r,
  Prefix (TS p e payload items i id qr) 6 (TRecord j q b tp r) <->
  AT1 items i j qr q /\ AT2 p payload id b tp /\ AT3 e tp r /\ AT4 p e q tp r.
Proof.
  intros p e payload items i id qr j q b tp r. split.
  - intro P.
    (* Replay the six Pass witnesses from Start in their original order. *)
    do 6 (let step := fresh "step" in destruct P as (_ & ? & P & step); revert step).
    cbn [Prefix] in P. subst.
    intros (j' & q' & J & ->) (N & b' & I & ->) (tp' & D & ->)
      (r' & REC & ->) [[B L] ->] [H E].
    injection E as -> -> -> -> ->.
    unfold AT2, AT4, RecOK. tauto.
  - intros (J & (N & I & D) & REC & (B & H) & L).
    assert (P : Prefix (TS p e payload items i id qr) 0 Start) by reflexivity.
    advance_T P (TBasis j q). { now exists j, q. }
    advance_T P (TBytes j q b). { split; [exact N|now exists b]. }
    advance_T P (TPayload j q b tp). { now exists tp. }
    advance_T P (TRecord j q b tp r). { now exists r. }
    advance_T P (TRecord j q b tp r). { split; [now split|reflexivity]. }
    advance_T P (TRecord j q b tp r). { now split. }
    exact P.
Qed.

(* Conversely, any failure reached before TS6 fixes the actual DW
   and prevents even the next prefix, regardless of later checks. *)
Theorem TS_early_code : forall p e u sk h items i id qr k w why,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  let C := TS p e (pay u) items i id qr in
  k < 6 -> Prefix C k w -> Fail C k w why ->
  nth_error items i = Some (mkItem id (KT qr) (DW why)) /\
  forall v, ~ Prefix C (S k) v.
Proof.
  intros p e u sk h items i id qr k w why OK OUT POS C B P F.
  destruct (item_outcome p e u sk h items i _ OK OUT POS) as (_ & ROWS & _).
  pose proof (fail_stops C ROWS k w why P F) as STOP.
  split; [|intro v; apply STOP; lia].
  destruct (T4r_T_prefix p e u sk h items i id qr OK OUT POS)
    as (d & SLOT & [(l & v & code & L & Q & D & ->)|(j & q & b & tp & r & Q & _)]).
  - assert (E : code = why).
    { apply (first_unique C ROWS).
      - apply (first_at C l v); [cbn [C row_count TS]; lia|exact Q|exact D].
      - apply (first_at C k w); [cbn [C row_count TS]; lia|exact P|exact F]. }
    now subst code.
  - contradiction (STOP 6 _ B Q).
Qed.

(* G6 puts the referenced SQ strictly before this ST. A withheld SQ
   gives missing_basis regardless of its own refusal code. *)
Corollary TS1_withheld : forall p e u sk h items i id qr j why,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  nth_error items j = Some (mkItem qr KQ (DW why)) ->
  j < i /\ nth_error items i = Some (mkItem id (KT qr) (DW missing_basis)) /\
  forall v, ~ Prefix (TS p e (pay u) items i id qr) 1 v.
Proof.
  intros p e u sk h items i id qr j why OK OUT POS W.
  destruct (G_output p e u sk OK) as (h' & xs & E & _ & AL & _ & ND).
  rewrite OUT in E. injection E as _ <-.
  split.
  { destruct OK as (_ & _ & _ & _ & _ & _ & _ & _ & EAR).
    destruct (EAR i id qr POS) as (l & ev & off & len & pr & LT & SQpos).
    destruct (aligned_index_back items _ l _ AL SQpos) as (x & AT & PID & _).
    now rewrite <- (unique_position _ _ item_pid items _ _ _ _ ND W AT PID). }
  apply (TS_early_code p e u sk h items i id qr 0 Start missing_basis OK OUT POS);
    [lia|reflexivity|].
  split; [|reflexivity]. intros (l & q & _ & J).
  pose proof (unique_position _ _ item_pid items _ _ _ _ ND W J eq_refl) as EQ.
  subst l. congruence.
Qed.

(* F-002. At count zero TS3 has no bytes to decode. *)
Corollary TS2_priority : forall p e u sk h items i id qr j q,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  AT1 items i j qr q -> key_count fst id (pay u) = 0 ->
  nth_error items i = Some (mkItem id (KT qr) (DW missing_payload)) /\
  forall v, ~ Prefix (TS p e (pay u) items i id qr) 2 v.
Proof.
  intros p e u sk h items i id qr j q OK OUT POS AT N.
  apply (TS_early_code p e u sk h items i id qr 1 (TBasis j q) missing_payload OK OUT POS).
  - lia.
  - apply prefix_step with (w := Start);
      [cbn [row_count TS]; lia|reflexivity|now exists j, q].
  - left. now split.
Qed.

(* A wrong language or binding masks even an invalid historical policy.
   Once Bind holds, every RecPol failure stops the response parser. *)
Corollary TS5_priority : forall p e u sk h items i id qr j q b tp r,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  let C := TS p e (pay u) items i id qr in
  Prefix C 4 (TRecord j q b tp r) ->
  (~ Bind e q tp r ->
    nth_error items i = Some (mkItem id (KT qr) (DW record_mismatch)) /\
    forall v, ~ Prefix C 5 v) /\
  (Bind e q tp r -> ~ RecPol (gp_scheme p) (env_h e) r ->
    nth_error items i = Some (mkItem id (KT qr) (DW invalid_record)) /\
    forall v, ~ Prefix C 6 v).
Proof.
  intros p e u sk h items i id qr j q b tp r OK OUT POS C P. split.
  - intro BAD. apply (TS_early_code p e u sk h items i id qr 4
      (TRecord j q b tp r) record_mismatch OK OUT POS); [lia|exact P|now split].
  - intros MATCH BAD. apply (TS_early_code p e u sk h items i id qr 5
      (TRecord j q b tp r) invalid_record OK OUT POS); [lia| |now split].
    apply prefix_step with (w := TRecord j q b tp r);
      [cbn [C row_count TS]; lia|exact P|now split].
Qed.

(* The premises of NV_b of ../E0B.md hold together: 𝒫₀ of A1-r5 §13.5 with a toy hash and a toy
   signature, ℓ = 1, and the decisions that gate_b computes there. Not a result of W9. *)
From Stdlib Require Import List Arith Bool String.
From Idris Require Import Types PolicyTypes W2Types InputSpec TextSpec ManifestAlg ManifestRefl
  CodecSpec CodecAlg CodecTypesAlg CodecRefl CodecTypesRefl TheoremsCodec TheoremsEnc GateA
  NonVacuitySpec NonVacuityA E0bReview E0bGate E0bCodec CheckForce CheckStatus CheckGate CheckCodec
  E0bReach CheckRows CheckReach CheckSignature.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- The parameters ---------- *)
(* One byte: the sum of the bytes. *)
Definition sum_hash (b : Bytes) : Bytes :=
  [byte (fold_left (fun a x => (a + byte_nat x) mod 256) b 0)].
(* The signature of an object is the object itself. The key is bound by its address. *)
Definition same_object (pk m sg : Bytes) : bool := beqb m sg.

Section Hash.
Variable Hash : Bytes -> Bytes.
Definition rv_w : ReviewParams := mkReviewParams
  (fun cc => mkId (digestB scheme0 Hash 1 LClaim cc)) (sig_ok_of scheme0 Hash 1 same_object).
(* The person number who has the public key ⟨who⟩. *)
Definition key (who : nat) : KeyId := key_id scheme0 Hash 1 [byte who].
Definition signature (who : nat) (b : Body) : Bytes := sig_bytes [byte who] (body_obj scheme0 1 b).
Definition says (who : nat) (v : Verdict) : Report :=
  let c := mkReportCore (rv_claim rv_w cc_w) (cc_tlang cc_w) (mkId who) (mkId 50) (key who) v 1 40
    (mkId 0) in
  mkReport (report_id scheme0 Hash 1 c) c (signature who (BodyR c)).
(* 1 is the Reject of A, 2 the Accept of B, the editor 5 answers the first one. *)
Definition r_w1 : Report := says 1 Reject.
Definition a_w2 : Report := says 2 Accept.
Definition answers (act : Action) : Event :=
  let c := mkEventCore (repid r_w1) act (mkId 5) (key 5) 1 (mkId 0) in
  mkEvent c (signature 5 (BodyE c)).

(* ---------- The premises of NV_b (1) and (2) except the different addresses ---------- *)
Definition Premises2 : Prop :=
  (HashOk scheme0 Hash /\ NumberOk 1) /\
  SignedAccept scheme0 Hash 1 rv_w cc_w t_w a_w2 /\
  (SignedR scheme0 Hash 1 rv_w r_w1 /\ rc_claim (rep_core r_w1) = rv_claim rv_w cc_w /\
   rc_verdict (rep_core r_w1) <> Accept /\
   rc_reviewer (rep_core a_w2) <> rc_reviewer (rep_core r_w1)) /\
  (key 1 <> key 2 /\ key 5 <> key 2 /\ key 5 <> key 1) /\
  forall x, In x [answers Withdraw; answers (Supersede (repid a_w2))] ->
    SignedE scheme0 rv_w x /\ ec_target (ev_core x) = repid r_w1.

(* ---------- The decision on the translation of NV_a(i) ---------- *)
Definition one : Bytes := [byte 1].
Definition zero : Bytes := [byte 0].
(* Π′ has the reviewers B and A, the registry the editor. *)
Definition env_w2 : Env := with_policy (env_i zero) (policy2 (env_i zero) a_w2 (mkId 0) r_w1).
Definition registry_w (rows : list Row) : Registry :=
  mkRegistry (mkId 0) (editors2 a_w2 r_w1 (answers Withdraw)) rows.
Definition decide (rows : option (list Row)) : option DecisionB :=
  at_b (gate_b P0 rv_w env_w2 (option_map registry_w rows) (unit_T one zero)) 1.
Definition number (x : ProtoId * ReportId) : nat :=
  if id_eq_dec (snd x) (repid a_w2) then 2 else if id_eq_dec (snd x) (repid r_w1) then 1 else 0.
Definition shown (d : option DecisionB) : string * (list nat * nat) := match d with
  | Some (DTb tr) => match trb_st tr with
    | Unreviewed_b => ("Unreviewed"%string, ([], trb_vu tr))
    | Reviewed V => ("Reviewed"%string, (map number V, trb_vu tr)) end
  | Some (DWb (By_review review_unavailable)) => ("review_unavailable"%string, ([], 0))
  | Some (DWb (By_review review_negative)) => ("review_negative"%string, ([], 0))
  | _ => ("another decision"%string, ([], 0)) end.
End Hash.

(* ---------- NV_sat_b ---------- *)
(* A value that the reader gives back is encodable, C2. *)
Lemma by_reading {A} (F : Format A) p v : Laws True F p -> dec p (enc F v) = Some v -> Enc F v.
Proof. intros [_ L] E. exact (proj1 (dec_c2 _ _ L _ _ E)). Qed.
Lemma P0_params : EncParams P0.
Proof.
  split; [intro k; apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate|].
  split; [|split]; intros b v E.
  - assert (In v [sk1; sk2; sk3; sk4]) as I.
    { revert E. cbn [gp_dec_sk P0]. unfold dec_sk0.
      destruct (map byte_nat b) as [|[|[|[|[|[|k]]]]] [|? ?]]; try discriminate;
        intro E; injection E as <-; cbn; tauto. }
    assert (forall x, dec (prs scheme0 RSk) (enc (fSk scheme0) x) = Some x -> Enc (fSk scheme0) x) as K
      by (intros x R; exact (proj1 (C2_holds scheme0 RSk _ _ R))).
    destruct I as [<-|[<-|[<-|[<-|[]]]]]; apply K; vm_compute; reflexivity.
  - assert (v = tp0) as ->.
    { revert E. cbn [gp_dec_tp P0]. unfold dec_tp0.
      destruct (map byte_nat b) as [|[|k] [|? ?]]; try discriminate. intro E. now injection E as <-. }
    refine (proj1 (C2_holds scheme0 RTP (enc (fTP scheme0) tp0) tp0 _)). vm_compute. reflexivity.
  - assert (v = gs0) as ->.
    { revert E. cbn [gp_parseT P0]. unfold parseT0.
      destruct (map byte_nat b) as [|[|k] [|? ?]]; try discriminate. intro E. now injection E as <-. }
    apply (by_reading _ (pList pSeg)); [apply laws_list, laws_seg|vm_compute; reflexivity].
Qed.
(* The same address for all reports: the length of their label, 16, stands in the eighth byte. *)
Definition report_hash (b : Bytes) : Bytes :=
  if byte_nat (nth 7 b (byte 0)) =? 16 then [byte 0] else sum_hash b.
Lemma rows_are_signed Hash : In Hash [sum_hash; report_hash] -> Premises2 Hash.
Proof.
  assert (forall s v, dec (pReport s) (enc (fReport s) v) = Some v -> Enc (fReport s) v) as R
    by (intros s v; apply by_reading, laws_report).
  assert (forall s v, dec (pEvent s) (enc (fEvent s) v) = Some v -> Enc (fEvent s) v) as E
    by (intros s v; apply by_reading, laws_event).
  intros [<-|[<-|[]]]; (split; [split; [|apply small_u64; now apply Nat.leb_le]|]);
    [now intro b| |intro b; unfold report_hash; now destruct (_ =? _)|]; (split; [|split; [|split]]).
  1, 5: split; [split; [apply R|split]; vm_compute; reflexivity|]; split; [reflexivity|];
    split; [now split|]; split; [apply Nat.leb_le|apply Nat.ltb_lt]; reflexivity.
  1, 4: split; [split; [apply R|split]; vm_compute; reflexivity|];
    split; [reflexivity|]; split; discriminate.
  1, 3: vm_compute; repeat split; discriminate.
  all: intros x [<-|[<-|[]]]; (split; [split; [apply E|]; vm_compute; reflexivity|reflexivity]).
Qed.
Theorem NV_sat_b :
  (1 <= hash_bytes (gp_scheme P0) /\ 2 <= gp_nmax P0) /\
  (NV_GB P0 /\ NV_FR P0 /\ NV_DEC P0 /\ EncParams P0) /\
  Premises2 sum_hash /\ repid (r_w1 sum_hash) <> repid (a_w2 sum_hash).
Proof.
  split; [exact P0_domain|]. split; [exact (conj P0_NV_GB (conj P0_NV_FR (conj P0_NV_DEC P0_params)))|].
  split; [apply rows_are_signed; now left|]. vm_compute. discriminate.
Qed.
(* The cores and the addresses in numbers. *)
Example the_reports :
  let core who k v := mkReportCore (mkId 58) (mkId 2) (mkId who) (mkId 50) (mkId k) v 1 40 (mkId 0) in
  rep_core (r_w1 sum_hash) = core 1 165 Reject /\ repid (r_w1 sum_hash) = mkId 113 /\
  rep_core (a_w2 sum_hash) = core 2 166 Accept /\ repid (a_w2 sum_hash) = mkId 114 /\
  key sum_hash 5 = mkId 169.
Proof. vm_compute. repeat split. Qed.
(* A signature of the witness fits one key and one body. *)
Theorem one_signature_one_row s Hash n k k' b b' x : EncBody s b -> EncBody s b' ->
  sig_ok_of s Hash n same_object k b x = true -> sig_ok_of s Hash n same_object k' b' x = true ->
  k = k' /\ b = b'.
Proof.
  unfold sig_ok_of, same_object. intros E E'.
  destruct (dec (pPair pBytes pBytes) x) as [[pk sg]|]; [|discriminate].
  rewrite !andb_true_iff, !beqb_eq. intros [K O] [K' O']. apply id_eqb_spec in K, K'.
  split; [congruence|]. rewrite <- O' in O. clear - E E' O.
  set (body := fun v : {m : LabelB & LabelTyB m} => match v with
    | existT _ LReport c => Some (BodyR c) | existT _ LEvent c => Some (BodyE c) | _ => None end).
  destruct b as [c|c], b' as [c'|c'];
    match type of O with body_obj _ _ ?u = body_obj _ _ ?v =>
      let l := match u with BodyR _ => LReport | _ => LEvent end in
      let l' := match v with BodyR _ => LReport | _ => LEvent end in
      pose proof (f_equal body (C4_b s n l l' c c' E E' O)) as Q end; cbn in Q; congruence.
Qed.

(* ---------- The decisions ---------- *)
Definition registries : list (option (list Row)) :=
  let h := sum_hash in let r := RowR 1 (r_w1 h) in let a := RowR 1 (a_w2 h) in
  let off := RowE 1 (answers h Withdraw) in
  let new := RowE 1 (answers h (Supersede (repid (a_w2 h)))) in
  [None; Some []; Some [r]; Some [r; off]; Some [r; a]; Some [r; a; off]; Some [r; a; new]; Some [a]].
Definition witness : list (nat * list (Time * (string * (list nat * nat)))) :=
  combine (seq 1 8) (map (fun x => [(t_w, shown sum_hash (decide sum_hash x))]) registries).
Compute witness.
(* Each of these registries is built by S8, row by row, and every row is admitted by the time 1. *)
Theorem witness_is_published rows : In (Some rows) registries ->
  Published scheme0 sum_hash 1 (rv_w sum_hash) (env_policy (env_w2 sum_hash)) (registry_w sum_hash rows) /\
  By t_w (registry_w sum_hash rows).
Proof.
  destruct NV_sat_b as (_ & _ & (_ & A & (R & C & V & W) & (K1 & K2 & K3) & X) & D).
  assert (bounded_digest scheme0 (id_nat (@mkId PolicyTag 0))) as Z by (apply Nat.ltb_lt; reflexivity).
  pose proof (fun x S N Q => history_is_published P0 (rv_w sum_hash) sum_hash 1 (env_i zero) cc_w
    (a_w2 sum_hash) (mkId 0) A Z (r_w1 sum_hash) x R C V W D S N Q) as H.
  destruct (X _ (or_introl eq_refl)) as [S1 N1].
  pose proof (fun x (E : ec_key (ev_core x) = key sum_hash 5) => conj K1 (conj
    (fun Q => False_ind (ec_actor (ev_core x) = mkId 2) (K2 (eq_trans (eq_sym E) Q)))
    (fun Q => False_ind (ec_actor (ev_core x) = mkId 1) (K3 (eq_trans (eq_sym E) Q))))) as K.
  pose proof (H _ S1 N1 (or_introl eq_refl) (K (answers sum_hash Withdraw) eq_refl)) as H1.
  destruct (X _ (or_intror (or_introl eq_refl))) as [S2 N2].
  pose proof (H _ S2 N2 (or_intror eq_refl) (K (answers sum_hash (Supersede (repid (a_w2 sum_hash)))) eq_refl)) as H2.
  assert (forall k, By t_w (registry2 (a_w2 sum_hash) (mkId 0) (r_w1 sum_hash) (answers sum_hash Withdraw) k))
    as B1 by (intro k; exact (proj2 (proj2 (H1 k)))).
  pose proof (seats2 P0 (rv_w sum_hash) sum_hash 1 (env_i zero) cc_w (a_w2 sum_hash) (mkId 0) A
    (r_w1 sum_hash) (answers sum_hash Withdraw) R W S1) as Seats.
  intros [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; [discriminate E|injection E as <-..].
  - exact (conj (proj1 (H1 0)) (B1 0)).
  - exact (conj (proj1 (H1 1)) (B1 1)).
  - split; [|intros y [<-|[<-|[]]]; apply Nat.leb_le; reflexivity].
    refine (published_row _ _ _ _ _ (registry_w sum_hash [RowR 1 (r_w1 sum_hash)])
      (RowE 1 (answers sum_hash Withdraw)) (proj1 (H1 1)) _).
    split; [intros y [<-|[]]; (split; [apply Nat.le_refl|intros []])|]. exists (r_w1 sum_hash).
    split; [|exact (proj2 (proj2 (Seats 1 _)))]. split; [exists 1; now left|].
    split; [reflexivity|]. intros new Q. discriminate Q.
  - exact (conj (proj1 (H1 2)) (B1 2)).
  - exact (conj (proj1 (H1 3)) (B1 3)).
  - exact (conj (proj1 (H2 3)) (proj2 (proj2 (H2 3)))).
  - split; [|intros y [<-|[]]; apply Nat.leb_le; reflexivity].
    refine (published_row _ _ _ _ _ (registry_w sum_hash []) (RowR 1 (a_w2 sum_hash))
      (proj1 (H1 0)) _). split; [intros y []|].
    split; [split; [reflexivity|intros _; split; apply Nat.leb_le; reflexivity]|].
    split; [exact (proj1 (Seats 0 _))|]. intros _ (w' & o & [] & _).
Qed.
(* The premises of ENC_b hold on these inputs as well, so every output is encodable. *)
Theorem witness_is_encodable : Premises P0 (env_w2 sum_hash) (unit_T one zero) /\
  forall x, In x registries -> let rv := option_map (registry_w sum_hash) x in
    match rv with Some g => Enc (fRegistry scheme0) g | None => True end /\
    Enc (fUnitB scheme0) (gate_b P0 (rv_w sum_hash) (env_w2 sum_hash) rv (unit_T one zero)).
Proof.
  assert (forall t v, dec (prs scheme0 t) (enc (fmt scheme0 t) v) = Some v -> Enc (fmt scheme0 t) v) as R
    by (intros t v E; exact (proj1 (C2_holds scheme0 t _ _ E))).
  assert (forall A (F : Format A) v, Enc F v -> Enc (fList F) [v]) as L
    by (intros A F v E; split; [apply (small_u64 1), Nat.leb_le; reflexivity|now constructor]).
  assert (Premises P0 (env_w2 sum_hash) (unit_T one zero)) as K.
  { split; [exact P0_params|]. split; [apply (R RManifest); vm_compute; reflexivity|].
    split; [apply (R RPolicy); vm_compute; reflexivity|].
    split; [apply L, (R RPolicy); vm_compute; reflexivity|].
    split; [apply L, (R RRecord); vm_compute; reflexivity|].
    split; [apply (R RContext); vm_compute; reflexivity|].
    split; [apply (small_u64 1), Nat.leb_le; reflexivity|apply (R RRawUnit); vm_compute; reflexivity]. }
  split; [exact K|]. intros x I rv. enough (match rv with Some g => Enc (fRegistry scheme0) g
    | None => True end) as Rv by exact (conj Rv (ENC_b P0 _ _ _ _ K Rv)).
  repeat destruct I as [<-|I]; try exact Logic.I; try destruct I;
    apply (by_reading _ (pRegistry scheme0)); try apply laws_registry; vm_compute; reflexivity.
Qed.
(* The addresses of the two reports must differ. With one address for all reports the other premises
   hold, but the event about the objection names the Accept as well. *)
Theorem one_address_is_not_enough : let h := report_hash in
  Premises2 h /\ repid (r_w1 h) = repid (a_w2 h) /\
  shown h (decide h (Some [RowR 1 (r_w1 h); RowR 1 (a_w2 h); RowE 1 (answers h Withdraw)])) =
    ("Unreviewed"%string, ([], 100)).
Proof. split; [apply rows_are_signed; right; now left|]. split; vm_compute; reflexivity. Qed.

Print Assumptions NV_sat_b.
Print Assumptions one_signature_one_row.
Print Assumptions witness_is_published.
Print Assumptions witness_is_encodable.
Print Assumptions one_address_is_not_enough.

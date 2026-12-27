(* W11. ENC of CodecSpec, first part: UnitW, DW, the header, the frames of the
   items and the length of the list. The widths come from G2–G6, so only
   kid(M) is left to a premise. What remains for the whole Unit are the
   quotes and the translations of the list, see unit_reduced. *)
From Stdlib Require Import List Arith FinFun Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec PolicySpec InputSpec
  GenericSpec AdmissibleA CodecSpec TheoremsCodec GateA GateASound GateAComplete
  TheoremsArea.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- The premises of §15 ---------- *)
Definition Inputs (s : Scheme) (e : Env) (u : RawUnit) : Prop :=
  Enc (fManifest s) (env_m e) /\ Enc (fPolicy s) (env_policy e) /\
  Enc (fList (fPolicy s)) (env_h e) /\ Enc (fList (fRecord s)) (env_o e) /\
  Enc (fContext s) (env_c e) /\ Enc u64 (env_t e) /\ Enc fRawUnit u.
Definition Premises (p : GateParams) (e : Env) (u : RawUnit) : Prop :=
  EncParams p /\ Inputs (gp_scheme p) e u.
(* These are the premises of R_ENC and no other ones. *)
Lemma premises_enc p e u V :
  R_ENC p e u V <-> (Premises p e u -> Enc (fUnit (gp_scheme p)) V).
Proof. unfold R_ENC, Premises, Inputs. tauto. Qed.

(* ---------- UnitW and DW ---------- *)
(* A refusal carries only a reason, and a reason is one byte. *)
Lemma unitw_enc s w : Enc (fUnit s) (UnitW w).
Proof. exact I. Qed.
Lemma dw_enc s w : Enc (fDecision s) (DW w).
Proof. exact I. Qed.
Lemma refusal_length s w :
  length (enc (fUnit s) (UnitW w)) = 2 /\ length (enc (fDecision s) (DW w)) = 2.
Proof. split; reflexivity. Qed.

(* ---------- Header ---------- *)
Section Released.
Variables (p : GateParams) (e : Env) (u : RawUnit) (h : Header) (l : list Item).
Local Abbreviation s := (gp_scheme p).
Hypothesis OUT : gate_a p e u = UnitOk h l.

(* The end of the policy iss + Δ is in u64 by G3 and the time is before it by
   G4. The other fields are the inputs checked by G3, G5 and G6. *)
Theorem header_widths :
  bounded (id_nat (h_uid h)) /\ h_kid h = gp_kid p (env_m e) /\
  bounded_digest s (id_nat (h_ppid h)) /\ WF_c s (h_c h) /\
  h_t h < iss (env_policy e) + ttl (env_policy e) /\
  bounded (iss (env_policy e) + ttl (env_policy e)).
Proof.
  destruct (T4 p e u h l OUT) as (sk & _ & AU & -> & _).
  destruct AU as (_ & (_ & _ & _ & BP & BE) & [_ T] & C & (_ & _ & (U & _) & _)).
  cbn [h_uid h_kid h_ppid h_c h_t].
  exact (conj U (conj eq_refl (conj (proj1 BP) (conj C (conj T BE))))).
Qed.
Corollary header_time : h_t h + 2 <= 2 ^ 64.
Proof.
  destruct header_widths as (_ & _ & _ & _ & T & B). unfold bounded, bounded_width in B. lia.
Qed.
(* The width of kid(M) is what the header needs, and nothing else. *)
Theorem header_enc : Enc (fHeader s) h <-> Enc (did s) (gp_kid p (env_m e)).
Proof.
  destruct header_widths as (U & K & P & C & _). pose proof header_time as T.
  apply area_context in C.
  assert (T' : bounded (h_t h)) by (unfold bounded, bounded_width; lia).
  assert (H : Enc (fHeader s) h <-> bounded (id_nat (h_uid h)) /\ Enc (did s) (h_kid h) /\
    bounded_digest s (id_nat (h_ppid h)) /\ Enc (fContext s) (h_c h) /\ bounded (h_t h))
    by reflexivity.
  rewrite H, K. tauto.
Qed.

(* ---------- List of the items ---------- *)
(* The frame of an item: its pid and its kind. *)
Definition FrameOk (it : Item) : Prop :=
  Enc sid (item_pid it) /\ Enc fKind (item_kind it).
Lemma item_enc it : FrameOk it ->
  (Enc (fItem s) it <-> Enc (fDecision s) (item_dec it)).
Proof.
  intros [P K]. assert (H : Enc (fItem s) it <-> Enc sid (item_pid it) /\
    Enc fKind (item_kind it) /\ Enc (fDecision s) (item_dec it)) by reflexivity.
  rewrite H. tauto.
Qed.
(* The list has the length and the frames of the skeleton. *)
Theorem list_widths : bounded (length l) /\ length l <= gp_nmax p /\ Forall FrameOk l.
Proof.
  destruct (T4 p e u h l OUT) as (sk & _ & AU & _ & AL & _).
  destruct AU as (_ & _ & _ & _ & (_ & N & (_ & B & F) & _)).
  assert (L : length l = length (sk_items sk)).
  { apply (f_equal (@length _)) in AL. now rewrite !length_map in AL. }
  rewrite L. split; [exact B|split; [exact N|]].
  apply Forall_forall. intros it I.
  apply (in_map (fun x => (item_pid x, item_kind x))) in I. rewrite AL in I.
  apply in_map_iff in I as (i & E & I). injection E as E1 E2.
  rewrite Forall_forall in F. destruct (F i I) as [P K].
  unfold FrameOk. rewrite <- E1, <- E2. split; [exact P|].
  destruct i as [q ev off len pr|q qr|q g b]; [exact Logic.I|exact K|exact (proj1 K)].
Qed.
Theorem list_enc :
  Enc (fList (fItem s)) l <-> Forall (fun it => Enc (fDecision s) (item_dec it)) l.
Proof.
  destruct list_widths as (B & _ & F). cbn [Enc fList].
  rewrite !Forall_forall in *. split.
  - intros [_ H] it I. exact (proj1 (item_enc it (F it I)) (H it I)).
  - intro H. split; [exact B|]. intros it I. exact (proj2 (item_enc it (F it I)) (H it I)).
Qed.
End Released.

(* ---------- The whole Unit ---------- *)
(* An equivalence: no width of the frame of the Unit is lost here. *)
Theorem unit_reduced : forall p e u h l, gate_a p e u = UnitOk h l ->
  (Enc (fUnit (gp_scheme p)) (gate_a p e u) <->
   Enc (did (gp_scheme p)) (gp_kid p (env_m e)) /\
   Forall (fun it => Enc (fDecision (gp_scheme p)) (item_dec it)) l).
Proof.
  intros p e u h l OUT. rewrite <- (header_enc p e u h l OUT), <- (list_enc p e u h l OUT), OUT.
  reflexivity.
Qed.
(* The premise on kid(M) is needed for every released unit, the empty one too. *)
Corollary kid_needed : forall p e u h l, gate_a p e u = UnitOk h l ->
  ~ Enc (did (gp_scheme p)) (gp_kid p (env_m e)) ->
  ~ Enc (fUnit (gp_scheme p)) (gate_a p e u).
Proof. intros p e u h l OUT N K. apply (unit_reduced p e u h l OUT) in K. exact (N (proj1 K)). Qed.
(* The form used by the next steps: the quotes and the translations are enough. *)
Theorem enc_by_facts : forall p e u,
  Enc (did (gp_scheme p)) (gp_kid p (env_m e)) ->
  (forall h l it, gate_a p e u = UnitOk h l -> In it l ->
     (forall q, item_dec it = DQ q -> Enc (fQuoteOut (gp_scheme p)) q) /\
     (forall tr, item_dec it = DT tr -> Enc (fTransOut (gp_scheme p)) tr)) ->
  Enc (fUnit (gp_scheme p)) (gate_a p e u).
Proof.
  intros p e u K F. destruct (gate_a p e u) as [h l|w] eqn:OUT; [|apply unitw_enc].
  rewrite <- OUT. apply (unit_reduced p e u h l OUT). split; [exact K|].
  apply Forall_forall. intros it I. destruct (F h l it eq_refl I) as [Q T].
  destruct (item_dec it) as [q|tr|w]; [now apply Q|now apply T|apply dw_enc].
Qed.
(* An output without facts: UnitW, the empty list, only DW. *)
Corollary enc_without_facts : forall p e u,
  Enc (did (gp_scheme p)) (gp_kid p (env_m e)) ->
  (forall h l it, gate_a p e u = UnitOk h l -> In it l -> exists w, item_dec it = DW w) ->
  Enc (fUnit (gp_scheme p)) (gate_a p e u).
Proof.
  intros p e u K W. apply (enc_by_facts p e u K). intros h l it OUT I.
  destruct (W h l it OUT I) as [w E]. rewrite E. split; discriminate.
Qed.

(* ---------- The bounds are exact ---------- *)
(* n items of an unknown kind with the pids 0, …, n − 1, and a policy that is in
   force only at the time t. *)
Definition sk_of (n : nat) : Sk :=
  mkSk (mkId 0) (map (fun i => SX (mkId i) 2 []) (seq 0 n)).
Definition params_of (s : Scheme) (n : nat) : GateParams :=
  mkGateParams s n (fun _ _ _ _ => None) (fun _ => Some (sk_of n)) (fun _ => None)
    (fun _ => None) (fun _ => mkId 0).
Definition env_of (t : Time) : Env :=
  mkEnv (mkManifest 0 [] []) (mkPolicy (mkId 0) t 1 [] [] [] [] [] []) [] []
    (mkContext (mkId 0) (mkId 0) (mkId 0) (mkId 0) None) t.
Lemma zero_fits w : bounded_width w 0.
Proof. apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate. Qed.
Lemma sk_of_items s n : bounded n ->
  bounded (length (sk_items (sk_of n))) /\ Forall (bounded_item s) (sk_items (sk_of n)) /\
  Forall tag_kept (sk_items (sk_of n)).
Proof.
  intro B. cbn [sk_items sk_of]. rewrite length_map, length_seq. split; [exact B|].
  split; apply Forall_forall; intros i I; apply in_map_iff in I as (k & <- & I).
  - apply in_seq in I. split; [|split; [apply small_u64; lia|exact (zero_fits 64)]].
    cbn [pid id_nat]. exact (Nat.lt_trans _ _ _ (proj2 I) B).
  - cbn. intuition discriminate.
Qed.
Lemma of_admitted s n t : bounded n -> t + 2 <= 2 ^ 64 ->
  AdmUnit (params_of s n) (env_m (env_of t)) (env_policy (env_of t))
    (env_c (env_of t)) (env_t (env_of t)) (sk_of n).
Proof.
  intros B T.
  assert (Bt : bounded t) by (unfold bounded, bounded_width; lia).
  assert (Bt' : bounded (t + 1)) by (unfold bounded, bounded_width; lia).
  assert (O : bounded 1) by (apply small_u64; lia). pose proof zero_fits as Z.
  destruct (sk_of_items s n B) as (L & F & _).
  split; [|split; [|split; [|split]]].
  - split; [split; constructor|]. split; [intros x []|]. split; [intros x []|].
    split; [intros x y []|]. split; [intros x []|]. split; [exact I|].
    split; [split; [intros x k []|split; intros x y k; intros; contradiction]|].
    split; [exact (Z 64)|]. split; [exact (Z 64)|]. split; [exact (Z 64)|]. now split.
  - split; [constructor|]. split; [apply le_n|]. split; [intros r []|]. split; [|exact Bt'].
    split; [exact (Z _)|]. split; [exact Bt|]. split; [exact O|].
    repeat first [split; [exact (Z 64)|constructor]|split].
  - split; cbn; lia.
  - repeat (split; [exact (Z 64)|]). exact I.
  - split; [|split; [|split; [split; [exact (Z 64)|now split]|]]].
    + cbn [sk_items sk_of]. rewrite map_map. cbn [pid].
      apply Injective_map_NoDup; [intros x y E; now injection E|apply seq_NoDup].
    + cbn. rewrite length_map, length_seq. apply le_n.
    + intros i a qr E. apply nth_error_In in E. cbn in E.
      apply in_map_iff in E as (k & E & _). discriminate.
Qed.
Lemma of_premises s n t : bounded n -> t + 2 <= 2 ^ 64 ->
  Premises (params_of s n) (env_of t) (mkRawUnit [] []).
Proof.
  intros B T. assert (Bt : bounded t) by (unfold bounded, bounded_width; lia).
  pose proof (of_admitted s n t B T) as (_ & (_ & _ & _ & P & _) & _ & C & _).
  pose proof (zero_fits 64) as Z. destruct (sk_of_items s n B) as (L & F & K).
  split; [split; [intro m; exact (zero_fits _)|split; [|split; discriminate]]|].
  - intros b sk E. injection E as <-. apply area_sk. exact (conj (conj Z (conj L F)) K).
  - split; [|split; [now apply area_policy|split; [|split; [|split; [now apply area_context|]]]]].
    + split; [exact Z|]. split; (split; [split; [exact Z|constructor]|exact I]).
    + split; [exact Z|constructor].
    + split; [exact Z|constructor].
    + split; [exact Bt|]. split; [exact Z|split; [exact Z|constructor]].
Qed.
(* Every length in u64 and every time up to 2^64 − 2 occur in an output, already
   under the premises of §15; longer lists and later times never do. *)
Theorem widths_exact : forall s n t,
  (exists p e u h l, gp_scheme p = s /\ Premises p e u /\ gate_a p e u = UnitOk h l /\
     length l = n /\ h_t h = t) <->
  bounded n /\ t + 2 <= 2 ^ 64.
Proof.
  intros s n t. split.
  - intros (p & e & u & h & l & _ & _ & OUT & <- & <-).
    split; [exact (proj1 (list_widths p e u h l OUT))|exact (header_time p e u h l OUT)].
  - intros [B T]. pose proof (of_admitted s n t B T) as A.
    destruct (T4c_unit (params_of s n) (env_of t) (mkRawUnit [] []) (sk_of n) eq_refl A)
      as (h & l & OUT & Eh & AL).
    exists (params_of s n), (env_of t), (mkRawUnit [] []), h, l.
    split; [reflexivity|]. split; [now apply of_premises|]. split; [exact OUT|].
    split; [|now rewrite Eh].
    apply (f_equal (@length _)) in AL. rewrite !length_map in AL.
    rewrite AL. cbn. now rewrite length_map, length_seq.
Qed.

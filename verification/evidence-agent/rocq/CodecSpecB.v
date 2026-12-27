(* W9. The bytes of E0b: the new records and sums, the types under the labels, addresses, the signed
   object and the field sig, the condition of ENC_b. Tables follow the section on coding of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63) and extend CodecSpec.v under
   the same number of the scheme (DECISION §62).
   Specification layer: no GateA*, GateB*, *Alg, *Refl or Theorems*, and no parser. *)
From Stdlib Require Import String List Arith.
From Idris Require Import Types PolicyTypes W2Types CodecSpec ReviewSpec AdmissibleB.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope format_scope.

(* ---------- Sums without parameters of σ ---------- *)
Definition fVerdict : Format Verdict :=
  fSum (fun v => con0 match v with Accept => 0 | Reject => 1 | Contested => 2 end).
(* The two reasons after the last one of E0a, 25 invalid_record. *)
Definition fReviewReason : Format ReviewReason :=
  fSum (fun v => con0 match v with review_unavailable => 26 | review_negative => 27 end).
(* The reasons of E0a keep the bytes of fReason. *)
Definition fReasonB : Format ReasonB := mkFormat
  (fun v => match v with Known_a w => enc fReason w | By_review w => enc fReviewReason w end)
  (fun v => match v with Known_a w => Enc fReason w | By_review w => Enc fReviewReason w end).

(* ---------- Labels ---------- *)
(* The 14 labels of E0a that have a type and the six of E0b. Unit and TransOut get the wider types,
   the empty type under input-Rv becomes Option Registry. *)
Inductive LabelB := Old (m : Label) | LClaim | LReport | LEvent | LNote | LKey | LRegistry.
Definition labelB_ds (m : LabelB) : string := match m with
  | Old m => label_ds m
  | LClaim => "idris:e0b:claim-t"
  | LReport => "idris:e0b:report"
  | LEvent => "idris:e0b:review-event"
  | LNote => "idris:e0b:review-note"
  | LKey => "idris:e0b:review-key"
  | LRegistry => "idris:e0b:review-registry" end%string.
Definition LabelTyB (m : LabelB) : Type := match m with
  | Old LTranslation => TransOutB
  | Old LUnit => UnitB
  | Old LInputRv => nat * option (option Registry)
  | Old m => LabelTy m
  | LClaim => CC
  | LReport => ReportCore
  | LEvent => EventCore
  | LNote => Text
  | LKey => Bytes
  | LRegistry => Registry end.
(* The labels of §15 whose types are still given outside of the scheme. *)
Definition reserved_labelsB : list string :=
  ["idris:e0:pep-exec"; "idris:e0:input-X"; "idris:e0:request"; "idris:e0:signed-unit";
   "idris:e0:ext-id"]%string.

(* ---------- The closed list of the types of C1–C3 ---------- *)
(* The records and the sums of E0b, the four types of the output that contain them, the types under
   the labels. *)
Inductive TyB :=
| BCC | BReportCore | BReport | BEventCore | BEvent | BRegistry
| BVerdict | BAction | BRow | BTSt | BReason
| BTransOut | BDecision | BItem | BUnit
| BUnder (m : LabelB).
Definition denB (t : TyB) : Type := match t with
  | BCC => CC | BReportCore => ReportCore | BReport => Report | BEventCore => EventCore
  | BEvent => Event | BRegistry => Registry
  | BVerdict => Verdict | BAction => Action | BRow => RegRow | BTSt => TStB | BReason => ReasonB
  | BTransOut => TransOutB | BDecision => DecisionB | BItem => ItemB | BUnit => UnitB
  | BUnder m => LabelTyB m end.

Section Scheme.
Variable s : Scheme.   (* ℓ = hash_bytes s *)

(* ---------- Reports, events, the registry ---------- *)
Definition fCC : Format CC :=
  fRow (cc_rev ~> did s ;; cc_aoff ~> u64 ;; cc_len ~> u64 ;; cc_src ~> fText ;; cc_tlang ~> sid ;;
        cc_segs ~> fList fSeg ;; cc_prov ~> sid ;; cc_mver ~> sid ;; cc_gl ~> fOption (did s)).
Definition fReportCore : Format ReportCore :=
  fRow (rc_claim ~> did s ;; rc_tlang ~> sid ;; rc_reviewer ~> sid ;; rc_proto ~> did s ;;
        rc_key ~> did s ;; rc_verdict ~> fVerdict ;; rc_iss ~> u64 ;; rc_exp ~> u64 ;;
        rc_why ~> did s).
Definition fReport : Format Report :=
  fRow (repid ~> did s ;; rep_core ~> fReportCore ;; rep_sig ~> fBytes).
Definition fAction : Format Action :=
  fSum (fun v => match v with Withdraw => con0 0 | Supersede new => con 1 (did s) new end).
Definition fEventCore : Format EventCore :=
  fRow (ec_target ~> did s ;; ec_act ~> fAction ;; ec_actor ~> sid ;; ec_key ~> did s ;;
        ec_iss ~> u64 ;; ec_why ~> did s).
Definition fEvent : Format Event := fRow (ev_core ~> fEventCore ;; ev_sig ~> fBytes).
Definition fRegRow : Format RegRow :=
  fSum (fun v => match v with
    | RowR w rp => con 0 (u64 ** fReport) (w, rp) | RowE w e => con 1 (u64 ** fEvent) (w, e) end).
Definition fRegistry : Format Registry :=
  fRow (reg_ppid ~> did s ;; reg_editors ~> fList (fAuthEntry s) ;; reg_rows ~> fList fRegRow).

(* ---------- Output ---------- *)
(* V increases strictly in the order of pairs; by C5 it is the order of their bytes. *)
Definition fTStB : Format TStB :=
  fSum (fun v => match v with
    | Unreviewed_b => con0 0 | Reviewed V => con 1 (fSet PairLt (did s ** did s)) V end).
Definition fTransOutB : Format TransOutB :=
  fRow (trb_pid ~> sid ;; trb_qref ~> sid ;; trb_rev ~> did s ;; trb_aoff ~> u64 ;;
        trb_len ~> u64 ;; trb_tlang ~> sid ;; trb_segs ~> fList fSeg ;; trb_st ~> fTStB ;;
        trb_rid ~> did s ;; trb_prov ~> sid ;; trb_mver ~> sid ;; trb_gl ~> fOption (did s) ;;
        trb_vu ~> u64).
Definition fDecisionB : Format DecisionB :=
  fSum (fun v => match v with
    | DQb q => con 0 (fQuoteOut s) q | DTb tr => con 1 fTransOutB tr | DWb w => con 2 fReasonB w end).
Definition fItemB : Format ItemB :=
  fRow (ib_pid ~> sid ;; ib_kind ~> fKind ;; ib_dec ~> fDecisionB).
Definition fUnitB : Format UnitB :=
  fSum (fun v => match v with
    | UnitOkB h items => con 0 (fHeader s ** fList fItemB) (h, items)
    | UnitWB w => con 1 fReasonB w end).

(* ---------- Values under the labels, obj, digest ---------- *)
Definition labelB_fmt (m : LabelB) : Format (LabelTyB m) :=
  match m return Format (LabelTyB m) with
  | Old m => match m return Format (LabelTyB (Old m)) with
    | LTranslation => fTransOutB
    | LUnit => fUnitB
    | LInputRv => u64 ** fOption (fOption fRegistry)
    | LEntry => label_fmt s LEntry | LAnchor => label_fmt s LAnchor
    | LManifest => label_fmt s LManifest | LPolicy => label_fmt s LPolicy
    | LPepRecord => label_fmt s LPepRecord | LSkeleton => label_fmt s LSkeleton
    | LTPayload => label_fmt s LTPayload | LQuote => label_fmt s LQuote
    | LInputO => label_fmt s LInputO | LInputH => label_fmt s LInputH
    | LPepSource => label_fmt s LPepSource end
  | LClaim => fCC
  | LReport => fReportCore
  | LEvent => fEventCore
  | LNote => fText
  | LKey => fBytes
  | LRegistry => fRegistry end.
Definition fmtB (t : TyB) : Format (denB t) :=
  match t return Format (denB t) with
  | BCC => fCC | BReportCore => fReportCore | BReport => fReport | BEventCore => fEventCore
  | BEvent => fEvent | BRegistry => fRegistry
  | BVerdict => fVerdict | BAction => fAction | BRow => fRegRow | BTSt => fTStB
  | BReason => fReasonB
  | BTransOut => fTransOutB | BDecision => fDecisionB | BItem => fItemB | BUnit => fUnitB
  | BUnder m => labelB_fmt m end.
(* n is the number of the scheme. *)
Definition objB (n : nat) (m : LabelB) (v : LabelTyB m) : Bytes :=
  enc (fObj n (labelB_ds m) (labelB_fmt m)) v.

Section Address.
Variables (Hash : Bytes -> Bytes) (n : nat).
(* The number d with BE_ℓ(d) = Hash(obj(m,v)), as digest of CodecSpec.v. *)
Definition digestB (m : LabelB) (v : LabelTyB m) : nat := be_value (Hash (objB n m v)).
Definition claim_id (cc : CC) : Digest := mkId (digestB LClaim cc).
Definition report_id (c : ReportCore) : ReportId := mkId (digestB LReport c).
(* A row does not keep the address of its event, gate_b does not use it. *)
Definition event_id (c : EventCore) : Digest := mkId (digestB LEvent c).
(* The field why of a report or of an event. *)
Definition note_id (x : Text) : Digest := mkId (digestB LNote x).
Definition key_id (pk : Bytes) : KeyId := mkId (digestB LKey pk).
Definition registry_id (g : Registry) : Digest := mkId (digestB LRegistry g).
(* x is None for a unit of gate_a and Some Rv for a unit of gate_b. *)
Definition dRv (x : option (option Registry)) : Digest := mkId (digestB (Old LInputRv) (n, x)).

(* ---------- The signature of a row ---------- *)
(* What is signed: the object of the core under its label. *)
Definition body_obj (b : Body) : Bytes := match b with
  | BodyR c => objB n LReport c | BodyE c => objB n LEvent c end.
Definition EncBody (b : Body) : Prop := match b with
  | BodyR c => Enc fReportCore c | BodyE c => Enc fEventCore c end.
(* The field sig: the public key, then the signature. *)
Definition sig_bytes (pk sg : Bytes) : Bytes := enc fBytes pk ++ enc fBytes sg.
(* The field x carries a key with the address k and a signature of b that is valid under it. *)
Definition Signature (verify : Bytes -> Bytes -> Bytes -> bool) (k : KeyId) (b : Body) (x : Bytes)
    : Prop := exists pk sg, Enc fBytes pk /\ Enc fBytes sg /\ x = sig_bytes pk sg /\
  key_id pk = k /\ verify pk (body_obj b) sg = true.
End Address.
End Scheme.

(* What sig_ok must be: false as well for a field that is not exactly two strings of Bytes. *)
Definition SigOk (s : Scheme) (Hash : Bytes -> Bytes) (n : nat)
    (verify : Bytes -> Bytes -> Bytes -> bool) (p : ReviewParams) : Prop :=
  forall k b x, rv_sig_ok p k b x = true <-> Signature s Hash n verify k b x.

(* ---------- The laws ---------- *)
(* C1–C3 for every type of the list. None of them has the frame of an item, so C1 needs no condition
   on ℓ. C4 is for the 20 labels with a type. *)
Definition C1_codecB (s : Scheme) (dec : forall t, Bytes -> option (denB t)) : Prop :=
  forall t, C1 (fmtB s t) (dec t).
Definition C2_codecB (s : Scheme) (dec : forall t, Bytes -> option (denB t)) : Prop :=
  forall t, C2 (fmtB s t) (dec t).
Definition C3_codecB (s : Scheme) : Prop := forall t, C3 (fmtB s t).
Definition C1r_codecB (s : Scheme) (prs : forall t, Bytes -> option (denB t * Bytes)) : Prop :=
  forall t, C1r (fmtB s t) (prs t).
Definition C4_codecB (s : Scheme) (n : nat) : Prop := C4_for labelB_ds LabelTyB (labelB_fmt s) n.

(* ---------- Encodability of the output ---------- *)
(* The premises of ENC, Enc(Rv) and Enc of an arbitrary V. ENC_b is
   forall p rp e rv u, R_ENC_b p e rv u (gate_b p rp e rv u). *)
Definition R_ENC_b (p : GateParams) (e : Env) (rv : option Registry) (u : RawUnit) (V : UnitB)
    : Prop :=
  let s := gp_scheme p in
  EncParams p ->
  Enc (fManifest s) (env_m e) -> Enc (fPolicy s) (env_policy e) ->
  Enc (fList (fPolicy s)) (env_h e) -> Enc (fList (fRecord s)) (env_o e) ->
  Enc (fContext s) (env_c e) -> Enc u64 (env_t e) -> Enc fRawUnit u ->
  Enc (fOption (fRegistry s)) rv ->
  Enc (fUnitB s) V.

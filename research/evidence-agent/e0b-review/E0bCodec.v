(* The bytes of the types of ../E0B.md with the combinators of the accepted CodecSpec.v: the new
   records and sums, the types under the labels, the condition of ENC_b. No reader is imported. They
   check the tables of the specification and are not a result of W9. *)
From Stdlib Require Import String List Arith.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec CodecSpec E0bReview E0bGate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope format_scope.

(* ---------- Sums without parameters of σ ---------- *)
Definition fVerdict : Format Verdict :=
  fSum (fun v => con0 match v with Accept => 0 | Reject => 1 | Contested => 2 end).
(* The numbers of Reason stay, the two new reasons follow the last one. *)
Definition reason_no (w : Reason) : nat := match w with
  | malformed_unit => 0 | invalid_snapshot => 1 | invalid_policy => 2 | stale_policy => 3
  | invalid_context => 4 | invalid_unit => 5 | missing_entry => 6 | evidence_revoked => 7
  | bad_span => 8 | unverified_boundary => 9 | context_mismatch => 10 | permission_denied => 11
  | permission_unknown => 12 | permission_revoked => 13 | unverified_page => 14
  | unsupported_type => 15 | missing_basis => 16 | missing_payload => 17 | missing_record => 18
  | ambiguous_payload => 19 | ambiguous_record => 20 | malformed_payload => 21
  | malformed_response => 22 | bad_segmentation => 23 | record_mismatch => 24
  | invalid_record => 25 end.
Definition fReasonB : Format ReasonB := fSum (fun v => con0 match v with
  | Known_a w => reason_no w
  | By_review review_unavailable => 26 | By_review review_negative => 27 end).

(* ---------- Labels ---------- *)
(* The labels of the scheme with a type keep their places, Unit, TransOut and input-Rv get the wider
   types of E0b. *)
Inductive LabelB := Old (m : Label) | LClaim | LReport | LEvent | LNote | LKey | LRegistry.
Definition labelB_ds (m : LabelB) : string := match m with
  | Old m => label_ds m
  | LClaim => "idris:e0b:claim-t" | LReport => "idris:e0b:report"
  | LEvent => "idris:e0b:review-event" | LNote => "idris:e0b:review-note"
  | LKey => "idris:e0b:review-key" | LRegistry => "idris:e0b:review-registry" end%string.
Definition LabelTyB (m : LabelB) : Type := match m with
  | Old LTranslation => TransOutB
  | Old LUnit => UnitB
  | Old LInputRv => nat * option (option Registry)
  | Old m => LabelTy m
  | LClaim => CC | LReport => ReportCore | LEvent => EventCore | LNote => Text | LKey => Bytes
  | LRegistry => Registry end.

Section Scheme.
Variable s : Scheme.
Definition fCC : Format CC :=
  fRow (cc_rev ~> did s ;; cc_aoff ~> u64 ;; cc_len ~> u64 ;; cc_src ~> fText ;; cc_tlang ~> sid ;;
        cc_segs ~> fList fSeg ;; cc_prov ~> sid ;; cc_mver ~> sid ;; cc_gl ~> fOption (did s)).
Definition fReportCore : Format ReportCore :=
  fRow (rc_claim ~> did s ;; rc_tlang ~> sid ;; rc_reviewer ~> sid ;; rc_proto ~> did s ;;
        rc_key ~> did s ;; rc_verdict ~> fVerdict ;; rc_iss ~> u64 ;; rc_exp ~> u64 ;; rc_why ~> did s).
Definition fReport : Format Report :=
  fRow (repid ~> did s ;; rep_core ~> fReportCore ;; rep_sig ~> fBytes).
Definition fAction : Format Action :=
  fSum (fun v => match v with Withdraw => con0 0 | Supersede n => con 1 (did s) n end).
Definition fEventCore : Format EventCore :=
  fRow (ec_target ~> did s ;; ec_act ~> fAction ;; ec_actor ~> sid ;; ec_key ~> did s ;;
        ec_iss ~> u64 ;; ec_why ~> did s).
Definition fEvent : Format Event := fRow (ev_core ~> fEventCore ;; ev_sig ~> fBytes).
Definition fRowOf : Format Row := fSum (fun v => match v with
  | RowR w rp => con 0 (u64 ** fReport) (w, rp) | RowE w e => con 1 (u64 ** fEvent) (w, e) end).
Definition fRegistry : Format Registry :=
  fRow (reg_ppid ~> did s ;; reg_editors ~> fList (fAuthEntry s) ;; reg_rows ~> fList fRowOf).

(* ---------- Output ---------- *)
(* V is a set in the order of the pairs; by C5 it is the order of the encodings. *)
Definition fTStB : Format TStB := fSum (fun v => match v with
  | Unreviewed_b => con0 0 | Reviewed V => con 1 (fSet PairLt (did s ** did s)) V end).
Definition fTransOutB : Format TransOutB :=
  fRow (trb_pid ~> sid ;; trb_qref ~> sid ;; trb_rev ~> did s ;; trb_aoff ~> u64 ;;
        trb_len ~> u64 ;; trb_tlang ~> sid ;; trb_segs ~> fList fSeg ;; trb_st ~> fTStB ;;
        trb_rid ~> did s ;; trb_prov ~> sid ;; trb_mver ~> sid ;; trb_gl ~> fOption (did s) ;;
        trb_vu ~> u64).
Definition fDecisionB : Format DecisionB := fSum (fun v => match v with
  | DQb q => con 0 (fQuoteOut s) q | DTb tr => con 1 fTransOutB tr | DWb w => con 2 fReasonB w end).
Definition fItemB : Format ItemB :=
  fRow (ib_pid ~> sid ;; ib_kind ~> fKind ;; ib_dec ~> fDecisionB).
Definition fUnitB : Format UnitB := fSum (fun v => match v with
  | UnitOkB h items => con 0 (fHeader s ** fList fItemB) (h, items)
  | UnitWB w => con 1 fReasonB w end).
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
  | LClaim => fCC | LReport => fReportCore | LEvent => fEventCore | LNote => fText
  | LKey => fBytes | LRegistry => fRegistry end.
Definition objB (n : nat) (m : LabelB) (v : LabelTyB m) : Bytes :=
  enc (fObj n (labelB_ds m) (labelB_fmt m)) v.
End Scheme.

(* The field sig: the public key, then the signature. *)
Definition sig_bytes (pk sg : Bytes) : Bytes := enc fBytes pk ++ enc fBytes sg.

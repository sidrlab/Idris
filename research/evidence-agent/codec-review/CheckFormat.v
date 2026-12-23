(* Checks of the format of ../CODEC.md on concrete values: constants, C1–C5 on
   samples of every type and constructor, refusals, bytes for check_tables.py.
   Concrete checks, not a proof of C1–C5. Commands: README.md. *)
From Stdlib Require Import String Ascii NArith Bool Arith List.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg ByteAlg NonVacuitySpec CodecTables.
From Idris Require ExamplesA.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

(* ---------- Conditions on the constants ---------- *)
Definition labels : list string :=
  ["idris:e0:entry"; "idris:e0:anchor"; "idris:e0:manifest"; "idris:e0:policy";
   "idris:e0:pep-record"; "idris:e0:skeleton"; "idris:e0:tpayload"; "idris:e0:quote";
   "idris:e0:translation"; "idris:e0:unit"; "idris:e0:input-O"; "idris:e0:input-H";
   "idris:e0:input-Rv"; "idris:e0:pep-source";
   "idris:e0:pep-exec"; "idris:e0:input-X"; "idris:e0:request"; "idris:e0:signed-unit";
   "idris:e0:ext-id"; "idris:e0b:claim-t"; "idris:e0b:report"]%string.
Fixpoint distinct (l : list string) : bool :=
  match l with [] => true | x :: r => negb (existsb (String.eqb x) r) && distinct r end.
Example labels_distinct : (length labels =? 21) && distinct labels = true.
Proof. vm_compute. reflexivity. Qed.
Example labels_ascii :
  forallb (fun s => forallb (fun a => nat_of_ascii a <? 128) (list_ascii_of_string s)) labels = true.
Proof. vm_compute. reflexivity. Qed.
Example parameters_fit : fits 64 n_sigma && fits 64 (2 * L + 18) && (0 <? L) = true.
Proof. vm_compute. reflexivity. Qed.
(* The numbers of an enumeration are its positions in the list of constructors. *)
Example numbers_are_positions :
  (forall o, nth_error all_op (num_op o) = Some o) /\
  (forall w, nth_error all_reason (num_reason w) = Some w) /\
  (forall s, nth_error all_status (num_status s) = Some s) /\
  (forall e, nth_error all_eff (num_eff e) = Some e) /\
  length all_op = 16 /\ length all_reason = 26.
Proof. repeat split; intros []; reflexivity. Qed.

(* ---------- C1 on samples: every type, every constructor ---------- *)
(* Probes: all fields of a record differ, so a swap of two fields changes the bytes. *)
Definition p_entry : Entry := {| eid := mkId 1; erev := mkId 2; rlen := Some 3; eobj := mkId 4;
  base := 5; txt := [6; 1576]; cl := [8; 1577]; cr := [9; 128512]; att := [12; 13; 12]; orig := mkId 14 |}.
Definition p_anchor : Anchor := {| aid := mkId 1; arev := mkId 2; aoff := 3; alen := 4;
  fac := mkId 5; page := mkId 6; label := [1633]; ast := candidate;
  basis := {| method := 8; reviewer := Some (mkId 9); prov := mkId 10 |} |}.
Definition p_anchor2 : Anchor := {| aid := mkId 256; arev := mkId 2; aoff := 3; alen := 4;
  fac := mkId 5; page := mkId 6; label := []; ast := unavailable;
  basis := {| method := 8; reviewer := None; prov := mkId 10 |} |}.
Definition p_manifest : Manifest :=
  {| schema := 1; entries := [p_entry]; anchors := [p_anchor; p_anchor2] |}.
Definition p_rule : Rule := {| rid := mkId 1; eff := DenyRule; rule_subj := OneOf [mkId 2];
  rule_obj := OneOf [mkId 4; mkId 3]; rule_ter := Any; rule_pur := OneOf []; rule_op := external_model;
  rule_prv := OneOf [mkId 6]; rule_basis := mkId 7; rule_from := 8; rule_until := 9 |}.
Definition p_rule2 : Rule := {| rid := mkId 10; eff := AllowRule; rule_subj := Any;
  rule_obj := Any; rule_ter := OneOf [mkId 11]; rule_pur := OneOf [mkId 12; mkId 13]; rule_op := citation;
  rule_prv := Any; rule_basis := mkId 14; rule_from := 15; rule_until := 16 |}.
Definition p_auth : AuthEntry := {| auth_reviewer := mkId 1; auth_key := mkId 2; auth_proto := mkId 3;
  auth_tl := OneOf [mkId 4; mkId 5]; auth_from := 6; auth_until := 7; auth_revoked := Some 8 |}.
Definition p_policy : Policy := {| policy_id := mkId 1; iss := 2; ttl := 3; rules := [p_rule; p_rule2];
  rvb := [(mkId 4, 5)]; rvo := [(mkId 6, 7)]; rve := [(mkId 8, 9); (mkId 10, 11)];
  rva := [(mkId 12, 13)]; auth := [p_auth] |}.
Definition p_context : RequestContext := {| c_subj := mkId 1; c_ter := mkId 2; c_pur := mkId 3;
  c_loc := mkId 4; c_sel := Some (mkId 5) |}.
Definition p_sk : Sk := {| sk_uid := mkId 1; sk_items :=
  [SQ (mkId 2) (mkId 3) 4 5 (Some {| requested_fac := mkId 6; fallback := true |});
   ST (mkId 7) (mkId 2); SX (mkId 8) 99 (bs [1; 2; 203])] |}.
Definition p_tp : TP := {| tp_proc := mkId 1; tp_tlang := mkId 2 |}.
Definition p_raw : RawUnit := {| sb := bs [1; 200]; pay := [(mkId 3, bs [201]); (mkId 5, [])] |}.
Definition p_record : PepRecord := {| rec_id := mkId 1; rec_op := ocr; rec_subj := mkId 2;
  rec_obj := mkId 3; rec_ter := mkId 4; rec_pur := mkId 5; rec_aoff := 6; rec_len := 7;
  rec_tlang := mkId 8; rec_gl := Some (mkId 9); rec_prov := mkId 10; rec_mver := mkId 11;
  rec_reqd := mkId 12; rec_resp := bs [13; 202]; rec_top := 15; rec_ppid := mkId 16 |}.
Definition p_seg : Seg := {| seg_off := 1; seg_len := 2; seg_tgt := [3; 1088] |}.
Definition p_quote pg : QuoteOut := {| q_pid := mkId 1; q_txt := [2; 1576]; q_ev := mkId 4; q_off := 5;
  q_len := 6; q_rev := mkId 7; q_obj := mkId 8; q_orig := mkId 9; q_aoff := 10; q_kid := mkId 11;
  q_ppid := mkId 12; q_page := pg; q_vu := 18 |}.
Definition p_page := Verified (mkId 13) [mkId 15; mkId 14; mkId 15] [mkId 16; mkId 17].
Definition p_trans : TransOut := {| tr_pid := mkId 1; tr_qref := mkId 2; tr_rev := mkId 3; tr_aoff := 4;
  tr_len := 5; tr_tlang := mkId 6; tr_segs := [p_seg]; tr_st := Unreviewed; tr_rid := mkId 7;
  tr_prov := mkId 8; tr_mver := mkId 9; tr_gl := Some (mkId 10); tr_vu := 11 |}.
Definition p_header : Header := {| h_uid := mkId 1; h_kid := mkId 2; h_ppid := mkId 3;
  h_c := p_context; h_t := 4 |}.
Definition it k d : Item := {| item_pid := mkId 1; item_kind := k; item_dec := d |}.
Definition p_unit : Unit := UnitOk p_header
  ([it KQ (DQ (p_quote p_page)); it KQ (DQ (p_quote NoClaim)); it KQ (DQ (p_quote (TextOnly (mkId 13))));
    it (KT (mkId 2)) (DT p_trans); it (KX 0) (DW unsupported_type)] ++
   map (fun w => it (KX 99) (DW w)) all_reason).

Example c1_inputs : rt (fManifest L) p_manifest /\ rt (fPolicy L) p_policy /\
  rt (fList (fPolicy L)) [p_policy; p_policy] /\ rt (fList (fRecord L)) [p_record; p_record] /\
  rt (fContext L) p_context /\ rt fRaw p_raw.
Proof. run. Qed.
Example c1_decoded : rt (fSk L) p_sk /\ rt (fTP L) p_tp /\ rt (fList fSeg) [p_seg; p_seg].
Proof. run. Qed.
Example c1_unit : rt (fUnit L) p_unit /\ rt (fUnit L) (UnitW malformed_unit).
Proof. run. Qed.
Example c1_enumerations : rt (fList (fEnum num_op all_op)) all_op /\
  rt (fList (fEnum num_eff all_eff)) all_eff /\ rt (fList (fEnum num_status all_status)) all_status /\
  rt (fList fBool) [false; true] /\ rt (fList fReason) all_reason.
Proof. run. Qed.
(* The address stands first: enc(x) = BE_ℓ(f) ‖ enc(x∖f). *)
Example address_first :
  enc (fEntry L) p_entry = be L 1 ++ enc (fEntryBody L)
    (erev p_entry, (rlen p_entry, (eobj p_entry, (base p_entry, (txt p_entry, (cl p_entry,
      (cr p_entry, (att p_entry, orig p_entry)))))))).
Proof. vm_compute. reflexivity. Qed.

(* ---------- C2 on samples: non-canonical bytes are rejected ---------- *)
Definition text_of (l : list nat) := be 8 (length l) ++ bs l.
Example utf8_refused :
  refused fText (text_of [192; 128]) /\          (* overlong U+0000 *)
  refused fText (text_of [224; 130; 128]) /\     (* overlong U+0080 *)
  refused fText (text_of [240; 130; 130; 172]) /\ (* overlong U+20AC *)
  refused fText (text_of [237; 160; 128]) /\     (* surrogate U+D800 *)
  refused fText (text_of [244; 144; 128; 128]) /\ (* U+110000 *)
  refused fText (text_of [216]) /\               (* incomplete sequence *)
  refused fText (text_of [168]) /\               (* continuation without a start *)
  refused fText (text_of [216; 40]).             (* wrong continuation *)
Proof. run. Qed.
Example utf8_edges : rt fText [0; 127; 128; 2047; 2048; 55295; 57344; 65279; 65535; 65536].
Proof. run. Qed.
Example ends_refused : refused (fTP L) (enc (fTP L) p_tp ++ [byte 0]) /\
  refused (fTP L) (removelast (enc (fTP L) p_tp)) /\ refused (fTP L) [].
Proof. run. Qed.
Example numbers_refused : refused fBool [byte 2] /\ refused (fOpt u64) (byte 2 :: be 8 0) /\
  refused (fPat u64) (byte 2 :: be 8 0) /\ refused (fEnum num_op all_op) [byte 16] /\
  refused fReason [byte 26] /\ refused fKind [byte 3] /\ refused (fUnit L) [byte 2; byte 0].
Proof. run. Qed.
(* The limits of Enc: widths on small ones, the 64-bit lengths by definition. *)
Example widths_refused : ok (dig 1) 255 = true /\ ok (dig 1) 256 = false /\
  ok (dig 0) 0 = true /\ ok (dig 0) 1 = false /\
  ok (fOpt (dig 1)) (Some 256) = false /\ ok (fPat (dig 1)) (OneOf [255; 256]) = false.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma lengths_in_area :
  (forall n, ok u64 n = fits 64 n) /\ (forall b, ok fBytes b = fits 64 (length b)) /\
  (forall x, ok fText x = forallb scalarb x && fits 64 (utf8len x)) /\
  (forall A (F : Fmt A) l, ok (fList F) l = fits 64 (length l) && forallb (ok F) l) /\
  (forall p g b, ok (fSItem L) (SX p g b) =
    fits 64 (id_nat p) && fits 64 g && negb (known g) && fits 64 (length b)).
Proof. repeat match goal with |- _ /\ _ => split end; intros; exact eq_refl. Qed.
Definition anchors_as (l : list Anchor) : Bytes := enc (fList (fAnchor L)) l.
Definition fAnchors := fSet (by_enc (fAnchor L)) (fAnchor L).
Example sets_refused : rt fAnchors [p_anchor; p_anchor2] /\
  refused fAnchors (anchors_as [p_anchor2; p_anchor]) /\ refused fAnchors (anchors_as [p_anchor; p_anchor]) /\
  dec (fList (fAnchor L)) (anchors_as [p_anchor2; p_anchor]) = Some [p_anchor2; p_anchor].
Proof. run. Qed.
(* K1 is not a part of Enc: equal ids with different contents are encodable. *)
Definition p_entry' : Entry := {| eid := mkId 1; erev := mkId 3; rlen := None; eobj := mkId 4;
  base := 5; txt := [7]; cl := []; cr := []; att := []; orig := mkId 14 |}.
Example equal_ids_encodable :
  rt (fManifest L) {| schema := 1; entries := [p_entry; p_entry']; anchors := [] |}.
Proof. run. Qed.
(* The manifest of ExamplesA lists its anchors as 2, 1: it is outside Enc. *)
Example unsorted_manifest : ok (fManifest L) ExamplesA.manifest = false.
Proof. vm_compute. reflexivity. Qed.

(* ---------- Skeleton items ---------- *)
Definition raw_item (g p : nat) (body : Bytes) : Bytes := enc fFrame (g, (mkId p, body)).
Definition sq_body : Bytes := enc (fSQb L) (mkId 1, (0, (1, None))).
Example broken_known_tag : refused (fSItem L) (raw_item tag_SQ 1 (removelast sq_body)) /\
  refused (fSItem L) (raw_item tag_SQ 1 (sq_body ++ [byte 0])) /\
  refused (fSItem L) (raw_item tag_ST 1 (be 8 1 ++ [byte 0])).
Proof. run. Qed.
Example unknown_tag_kept : rt (fSItem L) (SX (mkId 1) 99 (bs [120])) /\
  rt (fSItem L) (SX (mkId 1) 99 (bs [121])) /\ rt (fSItem L) (SX (mkId 1) 2 []).
Proof. run. Qed.
(* SX with a known tag has the bytes of SQ: outside Enc, C1 does not apply. *)
Example known_tag_outside : ok (fSItem L) (SX (mkId 1) tag_SQ sq_body) = false /\
  dec (fSItem L) (enc (fSItem L) (SX (mkId 1) tag_SQ sq_body)) = Some (SQ (mkId 1) (mkId 1) 0 1 None).
Proof. run. Qed.

(* ---------- C4 and C5 on samples ---------- *)
(* Two labels with the same bytes of the value: only the label separates them. *)
Definition empty_O := enc (u64 ** fList (fRecord L)) (n_sigma, []).
Definition empty_H := enc (u64 ** fList (fPolicy L)) (n_sigma, []).
Example labels_separate : empty_O = empty_H /\
  beqb (obj "idris:e0:input-O" (u64 ** fList (fRecord L)) (n_sigma, []))
       (obj "idris:e0:input-H" (u64 ** fList (fPolicy L)) (n_sigma, [])) = false.
Proof. run. Qed.
Example order_of_bytes : lexb (be L 255) (be L 256) = true /\ lexb (be 8 255) (be 8 256) = true /\
  lexb (be 8 256) (be 8 255) = false /\ lexb (be 8 7 ++ be L 256) (be 8 7 ++ be L 255) = false /\
  lexb (be 8 6 ++ be L 256) (be 8 7 ++ be L 255) = true.
Proof. run. Qed.

(* ---------- Bytes of the probes, to compare with an encoder written from the tables ---------- *)
Definition hex (b : Bytes) : string :=
  let d n := nth n ["0";"1";"2";"3";"4";"5";"6";"7";"8";"9";"a";"b";"c";"d";"e";"f"]%string ""%string in
  fold_right (fun x s => (d (byte_nat x / 16) ++ d (byte_nat x mod 16) ++ s)%string) ""%string b.
Definition entry_body e := (erev e, (rlen e, (eobj e, (base e, (txt e, (cl e, (cr e, (att e, orig e)))))))).
Definition anchor_body a := (arev a, (aoff a, (alen a, (fac a, (page a, (label a, (ast a, basis a))))))).
Definition policy_body p := (iss p, (ttl p, (rules p, (rvb p, (rvo p, (rve p, (rva p, auth p))))))).
Definition record_body r := (rec_op r, (rec_subj r, (rec_obj r, (rec_ter r, (rec_pur r, (rec_aoff r,
  (rec_len r, (rec_tlang r, (rec_gl r, (rec_prov r, (rec_mver r, (rec_reqd r, (rec_resp r,
  (rec_top r, rec_ppid r)))))))))))))).
Definition vectors : list (string * string) :=
  [("sk1", hex (enc (fSk L) sk1));
   ("numbers", hex (enc (fList (fEnum num_op all_op)) all_op ++ enc (fList (fEnum num_eff all_eff)) all_eff ++
      enc (fList (fEnum num_status all_status)) all_status ++ enc (fList fBool) [false; true])%list);
   ("entry", hex (obj "idris:e0:entry" (fEntryBody L) (entry_body p_entry)));
   ("anchor", hex (obj "idris:e0:anchor" (fAnchorBody L) (anchor_body p_anchor)));
   ("manifest", hex (obj "idris:e0:manifest" (fManifest L) p_manifest));
   ("policy", hex (obj "idris:e0:policy" (fPolicyBody L) (policy_body p_policy)));
   ("pep-record", hex (obj "idris:e0:pep-record" (fRecordBody L) (record_body p_record)));
   ("skeleton", hex (obj "idris:e0:skeleton" fBytes (enc (fSk L) p_sk)));
   ("raw-unit", hex (enc fRaw p_raw));
   ("tpayload", hex (obj "idris:e0:tpayload" fPay [(mkId 2, enc (fTP L) p_tp); (mkId 2, bs [203])]));
   ("quote", hex (obj "idris:e0:quote" (fQuote L) (p_quote p_page)));
   ("translation", hex (obj "idris:e0:translation" (fTrans L) p_trans));
   ("unit", hex (obj "idris:e0:unit" (fUnit L) p_unit));
   ("input-O", hex (obj "idris:e0:input-O" (u64 ** fList (fRecord L)) (1, [p_record; p_record])));
   ("input-H", hex (obj "idris:e0:input-H" (u64 ** fList (fPolicy L)) (1, [p_policy; p_policy])));
   ("input-Rv", hex (obj "idris:e0:input-Rv" (u64 ** fOpt (fEnum (fun x : Empty_set => match x with end) []))
      (1, None)));
   ("pep-source", hex (obj "idris:e0:pep-source" (@did L RevTag ** u64 ** u64 ** fText)
      (mkId 1, (2, (3, [1576; 1614])))))]%string.
Set Printing Width 100000.
Eval vm_compute in vectors.

(* ---------- Assumptions ---------- *)
Print Assumptions labels_distinct.
Print Assumptions labels_ascii.
Print Assumptions parameters_fit.
Print Assumptions numbers_are_positions.
Print Assumptions c1_inputs.
Print Assumptions c1_decoded.
Print Assumptions c1_unit.
Print Assumptions c1_enumerations.
Print Assumptions address_first.
Print Assumptions utf8_refused.
Print Assumptions utf8_edges.
Print Assumptions ends_refused.
Print Assumptions numbers_refused.
Print Assumptions widths_refused.
Print Assumptions lengths_in_area.
Print Assumptions sets_refused.
Print Assumptions equal_ids_encodable.
Print Assumptions unsorted_manifest.
Print Assumptions broken_known_tag.
Print Assumptions unknown_tag_kept.
Print Assumptions known_tag_outside.
Print Assumptions labels_separate.
Print Assumptions order_of_bytes.

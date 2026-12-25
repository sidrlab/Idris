(* W9. The bytes of one value under every new or widened label of E0b, ℓ = 32 and n = 1. The fields of a
   record differ, so a swap of two fields changes the bytes. TablesW9 prints them, the scenario compares them
   with E0B.md by research/evidence-agent/e0b-review/check_bytes.py. *)
From Stdlib Require Import String List.
From Idris Require Import Types PolicyTypes W2Types CodecSpec ReviewSpec AdmissibleB CodecSpecB
  CodecTypesAlgB.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition seg_v := mkSeg 1 2 [3; 1088].
Definition cc_v := mkCC (mkId 1) 2 3 [4; 1576] (mkId 5) [seg_v] (mkId 6) (mkId 7) (Some (mkId 8)).
Definition core_v v := mkReportCore (mkId 1) (mkId 2) (mkId 3) (mkId 4) (mkId 5) v 6 7 (mkId 8).
Definition report_v v := mkReport (mkId 9) (core_v v) [byte 10; byte 200].
Definition event_core_v a := mkEventCore (mkId 1) a (mkId 2) (mkId 3) 4 (mkId 5).
Definition event_v a := mkEvent (event_core_v a) [byte 6].
Definition editor_v := mkAuthEntry (mkId 1) (mkId 2) (mkId 3) (OneOf [mkId 4]) 5 6 (Some 7).
Definition registry_v := mkRegistry (mkId 1) [editor_v] ([RowR 2 (report_v Accept); RowR 3 (report_v Reject);
  RowR 4 (report_v Contested); RowE 5 (event_v Withdraw); RowE 6 (event_v (Supersede (mkId 7)))]).
Definition trans_v st := mkTransB (mkId 1) (mkId 2) (mkId 3) 4 5 (mkId 6) [seg_v] st (mkId 7) (mkId 8)
  (mkId 9) (Some (mkId 10)) 11.
Definition pairs_v : list (ProtoId * ReportId) := [(mkId 1, mkId 300); (mkId 2, mkId 5); (mkId 2, mkId 6)].
Definition quote_v := mkQuote (mkId 1) [2; 1576] (mkId 4) 5 6 (mkId 7) (mkId 8) (mkId 9) 10 (mkId 11)
  (mkId 12) NoClaim 18.
Definition unit_v := UnitOkB (mkHeader (mkId 1) (mkId 2) (mkId 3)
    (mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) None) 4)
  ([mkItemB (mkId 1) KQ (DQb quote_v); mkItemB (mkId 2) (KT (mkId 1)) (DTb (trans_v Unreviewed_b));
    mkItemB (mkId 3) (KT (mkId 1)) (DTb (trans_v (Reviewed pairs_v)))] ++
   map (fun w => mkItemB (mkId 4) (KT (mkId 1)) (DWb w)) all_reason_b).

Definition obj_of m v := map byte_nat (objB (mkScheme 32) 1 m v).
Definition vectors : list (string * list nat) := [
  ("claim-t", obj_of LClaim cc_v);
  ("report", obj_of LReport (core_v Reject));
  ("review-event", obj_of LEvent (event_core_v (Supersede (mkId 7))));
  ("review-note", obj_of LNote [1; 1576]);
  ("review-key", obj_of LKey [byte 1; byte 200]);
  ("review-registry", obj_of LRegistry registry_v);
  ("input-Rv of E0a", obj_of (Old LInputRv) (1, None));
  ("input-Rv without a registry", obj_of (Old LInputRv) (1, Some None));
  ("input-Rv", obj_of (Old LInputRv) (1, Some (Some registry_v)));
  ("translation", obj_of (Old LTranslation) (trans_v (Reviewed pairs_v)));
  ("unit", obj_of (Old LUnit) unit_v);
  ("refused unit", obj_of (Old LUnit) (UnitWB (Known_a malformed_unit)));
  ("sig", map byte_nat (sig_bytes [byte 1; byte 2] [byte 3]))
].

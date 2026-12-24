(* The bytes of one value under every new or widened label, ℓ = 32 and n = 1, for check_bytes.py.
   The fields of a record differ, so that a swap of two fields changes the bytes. *)
From Stdlib Require Import String List.
From Idris Require Import Types PolicyTypes W2Types CodecSpec CodecTypesAlg E0bReview E0bGate E0bCodec
  CheckCodec.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition seg := mkSeg 1 2 [3; 1088].
Definition cc := mkCC (mkId 1) 2 3 [4; 1576] (mkId 5) [seg] (mkId 6) (mkId 7) (Some (mkId 8)).
Definition core v := mkReportCore (mkId 1) (mkId 2) (mkId 3) (mkId 4) (mkId 5) v 6 7 (mkId 8).
Definition report v := mkReport (mkId 9) (core v) [byte 10; byte 200].
Definition by_event a := mkEventCore (mkId 1) a (mkId 2) (mkId 3) 4 (mkId 5).
Definition event a := mkEvent (by_event a) [byte 6].
Definition editor := mkAuthEntry (mkId 1) (mkId 2) (mkId 3) (OneOf [mkId 4]) 5 6 (Some 7).
Definition registry := mkRegistry (mkId 1) [editor] ([RowR 2 (report Accept); RowR 3 (report Reject);
  RowR 4 (report Contested); RowE 5 (event Withdraw); RowE 6 (event (Supersede (mkId 7)))]).
Definition trans st := mkTransB (mkId 1) (mkId 2) (mkId 3) 4 5 (mkId 6) [seg] st (mkId 7) (mkId 8)
  (mkId 9) (Some (mkId 10)) 11.
Definition V : list (ProtoId * ReportId) := [(mkId 1, mkId 300); (mkId 2, mkId 5); (mkId 2, mkId 6)].
Definition quote := mkQuote (mkId 1) [2; 1576] (mkId 4) 5 6 (mkId 7) (mkId 8) (mkId 9) 10 (mkId 11)
  (mkId 12) NoClaim 18.
Definition unit_b := UnitOkB (mkHeader (mkId 1) (mkId 2) (mkId 3)
    (mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) None) 4)
  ([mkItemB (mkId 1) KQ (DQb quote); mkItemB (mkId 2) (KT (mkId 1)) (DTb (trans Unreviewed_b));
    mkItemB (mkId 3) (KT (mkId 1)) (DTb (trans (Reviewed V)))] ++
   map (fun w => mkItemB (mkId 4) (KT (mkId 1)) (DWb w)) all_reason_b).

Definition obj_of m v := map byte_nat (objB (mkScheme 32) 1 m v).
Definition vectors : list (string * list nat) := [
  ("claim-t", obj_of LClaim cc);
  ("report", obj_of LReport (core Reject));
  ("review-event", obj_of LEvent (by_event (Supersede (mkId 7))));
  ("review-note", obj_of LNote [1; 1576]);
  ("review-key", obj_of LKey [byte 1; byte 200]);
  ("review-registry", obj_of LRegistry registry);
  ("input-Rv of E0a", obj_of (Old LInputRv) (1, None));
  ("input-Rv without a registry", obj_of (Old LInputRv) (1, Some None));
  ("input-Rv", obj_of (Old LInputRv) (1, Some (Some registry)));
  ("translation", obj_of (Old LTranslation) (trans (Reviewed V)));
  ("unit", obj_of (Old LUnit) unit_b);
  ("refused unit", obj_of (Old LUnit) (UnitWB (Known_a malformed_unit)));
  ("sig", map byte_nat (sig_bytes [byte 1; byte 2] [byte 3]))
].
Compute vectors.

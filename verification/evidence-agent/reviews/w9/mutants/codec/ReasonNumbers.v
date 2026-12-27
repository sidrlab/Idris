(* The number 25 is given to review_unavailable, 26 to invalid_record: the bytes of UnitW invalid_record.
   change CodecSpecB
   - review_unavailable => 26 |
   + review_unavailable => 25 |
   - (fun v => match v with Known_a w => enc fReason w |
   + (fun v => match v with Known_a invalid_record => enc (fSum (fun _ : Datatypes.unit => con0 26)) tt | Known_a w => enc fReason w |
   change CodecTypesAlgB
   - map Known_a all_reason ++ [By_review review_unavailable; By_review review_negative].
   + map Known_a (removelast all_reason) ++ [By_review review_unavailable] ++ map Known_a (skipn 25 all_reason) ++ [By_review review_negative].
   change CodecTypesReflB
   - Known_a w => reason_no w⏎    | By_review review_unavailable => 26 | By_review review_negative => 27 end)));
   + Known_a invalid_record => 26 | Known_a w => reason_no w⏎    | By_review review_unavailable => 25 | By_review review_negative => 27 end)));
   - Known_a w => reason_no w⏎    | By_review review_unavailable => 26 | By_review review_negative => 27 end)).⏎
   + Known_a invalid_record => 26 | Known_a w => reason_no w⏎    | By_review review_unavailable => 25 | By_review review_negative => 27 end)).⏎
   target TheoremsEncB old_reason *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types CodecSpec AdmissibleB CodecSpecB.
Import ListNotations.
(* The first part of E0a_keeps_its_bytes. *)
Definition E0a_keeps_its_bytes : Prop := forall s U, enc (fUnitB s) (iota U) = enc (fUnit s) U.
Theorem refuted : ~ E0a_keeps_its_bytes.
Proof. intro H. specialize (H (mkScheme 1) (UnitW invalid_record)). vm_compute in H. discriminate H. Qed.
Print Assumptions refuted.

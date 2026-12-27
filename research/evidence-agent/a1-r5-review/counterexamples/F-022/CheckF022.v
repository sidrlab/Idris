From Stdlib Require Import List Arith.
From Idris Require Import Types W2Types PolicyTypes ManifestSpec ManifestRefl
  BoundarySpec BoundaryAlg BoundaryRefl GateA ExamplesA.
Import ListNotations.

Definition pair := [1576; 1614].
Definition whole a := mkEntry (mkId 1) test_rev (Some 2) (mkId 7)
  0 pair [] [] a (mkId 9).
Definition tail_entry left a := mkEntry (mkId 2) test_rev (Some 2) (mkId 7)
  1 [1614] left [] a (mkId 9).
Definition short := tail_entry [].
Definition snap es := mkManifest 1 es [].

(* Table for these windows only. The cut is at j=1 with sot, j=0 without. *)
Definition answers (full_cut short_cut : option bool) : gbw_type :=
  fun _ bs _ j =>
    if bs then (if j =? 1 then full_cut else Some true)
    else (if j =? 0 then short_cut else Some true).
Definition cautious := answers (Some false) None.

Example coordinates :
  boundary_oracle cautious (whole []) 1 = Some false /\
  boundary_oracle cautious (tail_entry [1576] []) 0 = Some false /\
  boundary_oracle cautious (short []) 0 = None /\
  ask cautious (short []) 1 = None /\
  bstat cautious (whole [1]) 1 = BNo /\
  bstat cautious (short []) 0 = BUnk /\
  bstat cautious (short [1]) 0 = BYes.
Proof. vm_compute. repeat split. Qed.

Example internal_checks :
  (WF_K one_schema cautious (snap [short [1]]) /\
   BoundaryOK cautious (short [1]) 0) /\
  (WF_K one_schema all_boundaries (snap [whole []; short []]) /\
   BoundaryOK all_boundaries (whole []) 1 /\
   BoundaryOK all_boundaries (short []) 0).
Proof.
  split; split.
  - apply L3_5. vm_compute. reflexivity.
  - apply L4_1. reflexivity.
  - apply L3_5. vm_compute. reflexivity.
  - split; apply L4_1; reflexivity.
Qed.

Definition hdr := mkHeader (mkId 7) (mkId 5) (mkId 2) ctx 10.
Definition query g es e off :=
  run (params g (mkSk (mkId 7) [SQ qid (eid e) off 1 None]) provider_parse)
    (snap es) current [] [] [].
Definition single d := UnitOk hdr [mkItem qid KQ d].
Definition quote e off n x pos := DQ (mkQuote qid x (eid e) off n test_rev
  (eobj e) (orig e) pos (mkId 5) (mkId 2) NoClaim 28).
Definition mark_only e off := single (quote e off 1 [1614] 1).

Example quote_cases :
  query cautious [whole []] (whole []) 1 = single (DW bad_span) /\
  query cautious [tail_entry [1576] []] (tail_entry [1576] []) 0 = single (DW bad_span) /\
  query cautious [whole []; short []] (short []) 0 = single (DW unverified_boundary) /\
  query cautious [short [1]] (short [1]) 0 = mark_only (short [1]) 0 /\
  query all_boundaries [whole []; short []] (whole []) 1 = mark_only (whole []) 1 /\
  query all_boundaries [whole []; short []] (short []) 0 = mark_only (short []) 0.
Proof. vm_compute. repeat split. Qed.

Example conflicts :
  query cautious [whole [1]] (whole [1]) 1 = UnitW invalid_snapshot /\
  query cautious [short [1]; whole []] (short [1]) 0 = UnitW invalid_snapshot /\
  query (answers (Some false) (Some true)) [short []; whole []] (short []) 0 =
    UnitW invalid_snapshot /\
  query cautious [short [0]] (short [0]) 0 = UnitW invalid_snapshot.
Proof. vm_compute. repeat split. Qed.

Definition cuts := [mkSeg 0 1 [97]; mkSeg 1 1 [98]].
Definition rec_pair :=
  mkPepRecord (mkId 9) external_model (c_subj ctx) test_rev (c_ter ctx) (c_pur ctx)
    0 2 (mkId 4) (Some (mkId 13)) test_provider (mkId 7) (mkId 21) [byte1] 8 (mkId 1).
Definition translate g a :=
  run (params g (mkSk (mkId 7) [SQ qid (eid (whole a)) 0 2 None; translation_item])
              (fun _ => Some cuts))
    (snap [whole a]) current [old_policy] [rec_pair] body.
Definition with_pair d := UnitOk hdr
  [mkItem qid KQ (quote (whole []) 0 2 pair 0); mkItem tid (KT qid) d].
Definition released := DT (mkTrans tid qid test_rev 0 2 (mkId 4) cuts Unreviewed
  (mkId 9) test_provider (mkId 7) (Some (mkId 13)) 14).

Example translation_cases :
  translate cautious [] = with_pair (DW bad_segmentation) /\
  translate (answers None None) [] = with_pair (DW bad_segmentation) /\
  translate (answers None None) [1] = with_pair released /\
  translate all_boundaries [] = with_pair released.
Proof. vm_compute. repeat split. Qed.

Print Assumptions coordinates.
Print Assumptions internal_checks.
Print Assumptions quote_cases.
Print Assumptions conflicts.
Print Assumptions translation_cases.

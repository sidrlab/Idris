(* Final W13 review (T4r, A1-r5 §§9.2, 10), candidate
   a4e955085ec2432b1278e67ee8618a8813c93f1a. Built on top of the candidate
   library and the committed IndependentW13 of the definitions review, in a
   temporary directory outside the repository. Changes nothing in the
   candidate. Checks:
   1. T4r read through the second, flat transcription R_alt of the T4R
      formula (IndependentW13.R_equiv), and its unit part as the flat G table;
   2. R is never vacuous: for every input some Unit violates it, and when G
      fails R pins V to gate_a;
   3. reachability of row alternatives that ExamplesW13 does not exhibit:
      QS2 with len <> 0 and off + len > |txt|; TS7 with an empty target and
      with a No at an interior segment boundary q.off + g.off, each next to a
      control with the same offsets that releases DT. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec PolicySpec FirstFailureSpec
  FirstFailurePrefix FirstFailureRows FirstFailure GateA ExamplesA ExamplesW4.
From Idris Require IndependentW13 GateASound ExamplesW5 ExamplesW13.
Import ListNotations.

(* ---------- 1. T4r in the flat transcription ---------- *)
Theorem T4r_flat : forall p e u, IndependentW13.R_alt p e u (gate_a p e u).
Proof. intros p e u. apply IndependentW13.R_equiv. apply T4r. Qed.

Corollary unit_flat : forall p e u w,
  gate_a p e u = UnitW w <-> IndependentW13.G_first_flat p e u w.
Proof. intros p e u w. exact (proj1 (T4r_flat p e u) w). Qed.

(* ---------- 2. R is not a tautology on any input ---------- *)
Theorem R_never_vacuous : forall p e u, exists V, ~ FirstFailureSpec.R p e u V.
Proof.
  intros p e u.
  destruct (chain_outcome _ (G_rows p e u)) as [[_ NOF]|[_ (w & F & _)]].
  - exists (UnitW malformed_unit). intros [OBS _].
    exact (NOF malformed_unit (proj1 (OBS malformed_unit) eq_refl)).
  - exists (UnitOk header0 []). intros [OBS _].
    pose proof (proj2 (OBS w) F) as E. discriminate.
Qed.

Theorem R_pins_refusal : forall p e u V,
  (exists w, First (FirstFailureSpec.G p e u) w) ->
  FirstFailureSpec.R p e u V -> V = gate_a p e u.
Proof.
  intros p e u V [w F] [OBS _].
  rewrite (proj2 (OBS w) F). symmetry. exact (proj2 (proj1 (T4r p e u) w) F).
Qed.

(* ---------- 3. Row alternatives not shown by ExamplesW13 ---------- *)
(* QS2, second disjunct: nonzero length past the end of txt. QS1a and QS1b
   pass; G passes because the gate returns UnitOk. *)
Example qs2_out_of_range :
  gate_a (one_sq (eid entry) 2 4 None) ExamplesW13.qe no_payload =
    UnitOk header0 [mkItem qid KQ (DW bad_span)] /\
  IndependentW13.Ent (env_m ExamplesW13.qe) (eid entry) entry /\
  ~ RevE (env_policy ExamplesW13.qe) (eid entry) (env_t ExamplesW13.qe) /\
  4 <> 0 /\ 2 + 4 > length (txt entry).
Proof.
  split; [vm_compute; reflexivity|].
  split; [split; [left; reflexivity|reflexivity]|].
  split; [intros (th & H & _); exact H|].
  split; [discriminate|cbn; lia].
Qed.

(* TS7. Same offsets and lengths in all three runs; the control releases DT,
   so Partition and the remaining conditions hold for these offsets. *)
Definition split1 := [mkSeg 0 1 [97]; mkSeg 1 3 [98]].
Definition split1_empty := [mkSeg 0 1 []; mkSeg 1 3 [98]].
Definition no_at_one : gbw_type := fun _ _ _ i => if i =? 1 then Some false else Some true.
Definition trans1 := mkTrans tid qid test_rev 3 4 (mkId 4) split1 Unreviewed
  (mkId 9) test_provider (mkId 7) (Some (mkId 13)) 14.

Example ts7_alternatives :
  gate_a (params all_boundaries skeleton (fun _ => Some split1))
    ExamplesW5.env0 ExamplesW5.u0 = result ok_quote (DT trans1) /\
  gate_a (params all_boundaries skeleton (fun _ => Some split1_empty))
    ExamplesW5.env0 ExamplesW5.u0 = fails_t bad_segmentation /\
  gate_a (params no_at_one skeleton (fun _ => Some split1))
    ExamplesW5.env0 ExamplesW5.u0 = fails_t bad_segmentation /\
  q_off (quote0 verified0 28) + seg_off (mkSeg 1 3 [98]) = 1 /\
  no_at_one (win entry) (sotb entry) (eotb entry) (length (cl entry) + 0) = Some true /\
  no_at_one (win entry) (sotb entry) (eotb entry) (length (cl entry) + 4) = Some true /\
  no_at_one (win entry) (sotb entry) (eotb entry) (length (cl entry) + 1) = Some false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* By T4r_flat the two refusals are TS7 failures of position 1 in the flat
   table: only TS7 carries bad_segmentation. *)
Corollary ts7_flat :
  IndependentW13.TS_first_flat (params no_at_one skeleton (fun _ => Some split1))
    ExamplesW5.env0 (pay ExamplesW5.u0)
    [mkItem qid KQ ok_quote; mkItem tid (KT qid) (DW bad_segmentation);
     mkItem xid (KX 99) (DW unsupported_type)] 1 tid qid bad_segmentation.
Proof.
  destruct (T4r_flat (params no_at_one skeleton (fun _ => Some split1))
    ExamplesW5.env0 ExamplesW5.u0) as [_ ITEMS].
  destruct (ITEMS skeleton) as (h & I & OUT & _ & _ & ALL).
  { apply IndependentW13.G_ok_iff. split; [reflexivity|].
    apply GateASound.preflight_sound. vm_compute. reflexivity. }
  clear ITEMS.
  destruct ts7_alternatives as (_ & _ & E & _).
  rewrite E in OUT. injection OUT as _ <-.
  destruct (ALL 1 ltac:(cbn; lia) bad_segmentation) as (_ & T & _).
  apply (proj1 (T tid qid eq_refl)). reflexivity.
Qed.

Print Assumptions T4r_flat.
Print Assumptions unit_flat.
Print Assumptions R_never_vacuous.
Print Assumptions R_pins_refusal.
Print Assumptions qs2_out_of_range.
Print Assumptions ts7_alternatives.
Print Assumptions ts7_flat.

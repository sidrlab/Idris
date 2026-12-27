(* F-020. Synthetic inputs on the accepted W8 base. Only the answer of parseT
   changes; M, Π, H, O, c, t, the skeleton and the payload stay fixed.
   Part A: the witness of NV_a(i) (ExamplesW7.witness_i_P0), one segment.
   Part B: a two-segment Q «لا تفتح» with a confirmed interior boundary. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types GateA AdmissibleA GateASound
  NonVacuitySpec NonVacuityA ExamplesW7.
Import ListNotations.

Definition parse_with (gs : list Seg) (b : Bytes) : option (list Seg) :=
  match map byte_nat b with [0] => Some gs | _ => None end.
Definition parse_none (_ : Bytes) : option (list Seg) := None.

(* ---------- Part A: one segment over Q = ⟨U+0628⟩ ---------- *)

Definition PA (prs : Bytes -> option (list Seg)) : GateParams :=
  mkGateParams scheme0 2 gbw0 dec_sk0 dec_tp0 prs kid0.
Definition runA prs := gate_a (PA prs) (env_i b0) (unit_T b1 b0).
Definition outA d :=
  UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_i); mkItem (mkId 2) (KT (mkId 1)) d].
Definition transA gs :=
  mkTrans (mkId 2) (mkId 1) (mkId 10) 0 1 (mkId 2) gs Unreviewed (mkId 9) (mkId 3)
    (mkId 4) None 100.
Definition one (x : Text) := [mkSeg 0 1 x].
Definition DTA x := DT (transA (one x)).

(* The reference: parse_with gs0 is parseT0 extensionally on b0. *)
Example a_reference : runA (parse_with gs0) = outA (DT trans_w).
Proof. vm_compute. reflexivity. Qed.

(* U+0020, U+200E, U+200B, U+00A0, U+2060, U+FEFF, U+00AD, U+034F, U+3164,
   U+2029: TS7 passes, the unit is released with DT. *)
Example a_invisible_released :
  runA (parse_with (one [32]))    = outA (DTA [32]) /\
  runA (parse_with (one [8206]))  = outA (DTA [8206]) /\
  runA (parse_with (one [8203]))  = outA (DTA [8203]) /\
  runA (parse_with (one [160]))   = outA (DTA [160]) /\
  runA (parse_with (one [8288]))  = outA (DTA [8288]) /\
  runA (parse_with (one [65279])) = outA (DTA [65279]) /\
  runA (parse_with (one [173]))   = outA (DTA [173]) /\
  runA (parse_with (one [847]))   = outA (DTA [847]) /\
  runA (parse_with (one [12644])) = outA (DTA [12644]) /\
  runA (parse_with (one [8233]))  = outA (DTA [8233]).
Proof. vm_compute. repeat split. Qed.

(* Empty target, U+202E, U+2066 and a surrogate: TS7 gives bad_segmentation.
   A parseT that rejects the response gives malformed_response (TS6).
   Q is released unchanged in every case. *)
Example a_rejected :
  runA (parse_with (one []))      = outA (DW bad_segmentation) /\
  runA (parse_with (one [8238]))  = outA (DW bad_segmentation) /\
  runA (parse_with (one [8294]))  = outA (DW bad_segmentation) /\
  runA (parse_with (one [55296])) = outA (DW bad_segmentation) /\
  runA parse_none                 = outA (DW malformed_response).
Proof. vm_compute. repeat split. Qed.

(* The released DT with a blank target is admissible by the specification,
   not only computed by the algorithm: T4 on the same input. *)
Corollary a_blank_admissible :
  Admissible_a (PA (parse_with (one [32]))) (env_i b0) (unit_T b1 b0)
    (outA (DTA [32])).
Proof.
  rewrite <- (proj1 a_invisible_released). apply T4.
Qed.

(* ---------- Part B: Q = «لا تفتح», segments [0,3) and [3,7) ---------- *)

(* U+0644 U+0627 U+0020 U+062A U+0641 U+062A U+062D. *)
Definition neg_txt : Text := [1604; 1575; 32; 1578; 1601; 1578; 1581].
(* Whole revision of length 7; interior boundary 3 is confirmed by att,
   edges 0 and 7 by gbw0 (GB1/GB2). *)
Definition e_n : Entry :=
  mkEntry (mkId 1) (mkId 10) (Some 7) (mkId 20) 0 neg_txt [] [] [3] (mkId 30).
Definition M_n : Manifest := mkManifest 1 [e_n] [].
Definition sk_n : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 7 None; ST (mkId 2) (mkId 1)].
Definition dec_sk_n (b : Bytes) : option Sk :=
  match map byte_nat b with [1] => Some sk_n | _ => None end.
(* The record of NonVacuityA.r_w with len 7 (RecBind: r.len = q.len). *)
Definition r_n (br : Bytes) : PepRecord :=
  mkPepRecord (mkId 9) external_model (mkId 5) (mkId 10) (mkId 6) (mkId 7) 0 7
    (mkId 2) None (mkId 3) (mkId 4) (mkId 0) br 1 (mkId 1).
Definition env_n : Env := mkEnv M_n Pi_w [Pi_w] [r_n b0] c_w t_w.
Definition PB (prs : Bytes -> option (list Seg)) : GateParams :=
  mkGateParams scheme0 2 gbw0 dec_sk_n dec_tp0 prs kid0.
Definition runB prs := gate_a (PB prs) env_n (unit_T b1 b0).
Definition q_n := quote_w 1 10 20 30 neg_txt 7 0 NoClaim.
Definition outB d :=
  UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_n); mkItem (mkId 2) (KT (mkId 1)) d].
Definition transB gs :=
  mkTrans (mkId 2) (mkId 1) (mkId 10) 0 7 (mkId 2) gs Unreviewed (mkId 9) (mkId 3)
    (mkId 4) None 100.
Definition DTB gs := DT (transB gs).

(* "Do not " and "open" in ASCII; "Do " and "Open". *)
Definition do_not : Text := [68; 111; 32; 110; 111; 116; 32].
Definition do_ : Text := [68; 111; 32].
Definition open_ : Text := [111; 112; 101; 110].
Definition Open_ : Text := [79; 112; 101; 110].
Definition two (x y : Text) := [mkSeg 0 3 x; mkSeg 3 4 y].

Definition good  := two do_not open_.
Definition blank := two [32] open_.
Definition lrm   := two [8206] open_.
Definition empty := two [] open_.
Definition rlo   := two [8238] open_.
Definition wrong := two do_ open_.          (* visible, wrong: "Do open" *)
Definition whole := [mkSeg 0 7 Open_].      (* one visible word: "Open" *)
Definition gap   := [mkSeg 0 3 do_not].     (* source [3,7) not covered *)
Definition cut   := [mkSeg 0 2 do_not; mkSeg 2 5 open_].  (* boundary 2 not confirmed *)

Example b_released :
  runB (parse_with good)  = outB (DTB good) /\
  runB (parse_with blank) = outB (DTB blank) /\
  runB (parse_with lrm)   = outB (DTB lrm) /\
  runB (parse_with wrong) = outB (DTB wrong) /\
  runB (parse_with whole) = outB (DTB whole).
Proof. vm_compute. repeat split. Qed.

Example b_rejected :
  runB (parse_with empty) = outB (DW bad_segmentation) /\
  runB (parse_with rlo)   = outB (DW bad_segmentation) /\
  runB (parse_with gap)   = outB (DW bad_segmentation) /\
  runB (parse_with cut)   = outB (DW bad_segmentation) /\
  runB parse_none         = outB (DW malformed_response).
Proof. vm_compute. repeat split. Qed.

Corollary b_blank_admissible :
  Admissible_a (PB (parse_with blank)) env_n (unit_T b1 b0) (outB (DTB blank)).
Proof. rewrite <- (proj1 (proj2 b_released)). apply T4. Qed.

Print Assumptions a_reference.
Print Assumptions a_invisible_released.
Print Assumptions a_rejected.
Print Assumptions a_blank_admissible.
Print Assumptions b_released.
Print Assumptions b_rejected.
Print Assumptions b_blank_admissible.

(* F-021. Synthetic inputs on the accepted W8 base. One policy revision Π
   (pid 1, iss 0, Δ 100) for the whole run; only the time of gate_a changes,
   M, H, O, c, u and 𝒫₀ stay fixed. The unit computed at t_s = 9 is the
   stored SU; v1b is the part of V1 (A1-r5 §16.3) that depends on the model:
   Cur.pid = Meta.ppid, Fresh(Cur, t_r), Meta.t_s ≤ t_r and t_r < vu for every
   admitted element. Signature, key, format, request binding and S11 are
   assumed to pass and are not modelled.
   Part A: witness (i), Q and T; derived_display becomes Allow at 10.
   Part B: witness (iii), one Q only; citation becomes Allow at 10.
   Part C: witness (iii); Deny citation on [0,10), Allow on [0,100).
   Part D (control): witness (iii); Allow on [0,100), Deny from 10. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestAlg PolicyAlg GateA ViewSpec
  NonVacuitySpec NonVacuityA ExamplesW7.
Import ListNotations.

Definition hdr_at (t : Time) : Header := mkHeader (mkId 1) (mkId 0) (mkId 1) c_w t.

Definition admitted_ok (tr : Time) (it : Item) : bool :=
  match item_dec it with
  | DQ q => tr <? q_vu q
  | DT x => tr <? tr_vu x
  | DW _ => true
  end.
(* The model part of V1 for a stored UnitOk; UnitW is not used here. *)
Definition v1b (Pi : Policy) (U : Unit) (tr : Time) : bool :=
  match U with
  | UnitOk h items =>
      id_eqb (h_ppid h) (policy_id Pi) && fresh Pi tr && (h_t h <=? tr) &&
      forallb (admitted_ok tr) items
  | UnitW _ => false
  end.

Definition rule (k : nat) (e : Effect) (o : Op) (from until : Time) : Rule :=
  mkRule (mkId k) e Any Any Any Any o Any (mkId 1) from until.
Definition pol (rs : list Rule) : Policy := mkPolicy (mkId 1) 0 100 rs [] [] [] [] [].

(* ---------- Part A: Q and T, derived_display from 10 ---------- *)

Definition Pi_A : Policy :=
  pol [rho 1 citation; rho 2 translation; rho 3 external_model;
       rule 4 AllowRule derived_display 10 100].
Definition runA t := gate_a P0 (mkEnv M1 Pi_A [Pi_A] [r_w b0] c_w t) (unit_T b1 b0).
Definition UA9 : Unit :=
  UnitOk (hdr_at 9) [mkItem (mkId 1) KQ (DQ q_i);
                     mkItem (mkId 2) (KT (mkId 1)) (DW permission_unknown)].

Example a_at_9 : runA 9 = UA9.
Proof. vm_compute. reflexivity. Qed.

(* The fresh computation at 10 admits T; Q is the same element (STAB_a). *)
Example a_at_10 :
  runA 10 = UnitOk (hdr_at 10) [mkItem (mkId 1) KQ (DQ q_i);
                                mkItem (mkId 2) (KT (mkId 1)) (DT trans_w)].
Proof. vm_compute. reflexivity. Qed.

(* V1 accepts the stored unit at 10 and up to q_i's vu = 100; kid, ppid and
   the Q element are equal, the T element differs. *)
Example a_v1_accepts_stale :
  v1b Pi_A UA9 10 = true /\ v1b Pi_A UA9 99 = true /\ v1b Pi_A UA9 100 = false /\
  q_vu q_i = 100 /\ runA 10 <> UA9.
Proof. vm_compute. repeat split; discriminate. Qed.

(* view_t at 10 keeps the withheld block with its old reason. *)
Example a_view_keeps_wb :
  flat (view_t UA9 10) =
    [QB (QB_of q_i); WB (Some (mkId 2)) (Some (KT (mkId 1))) permission_unknown].
Proof. vm_compute. reflexivity. Qed.

(* ---------- Part B: one Q, citation from 10 ---------- *)

Definition Pi_B : Policy := pol [rule 1 AllowRule citation 10 100].
Definition runB t := gate_a P0 (mkEnv M3 Pi_B [Pi_B] [] c_w t) (unit_Q b3).
Definition UB9 : Unit := UnitOk (hdr_at 9) [mkItem (mkId 1) KQ (DW permission_unknown)].

Example b_at_9 : runB 9 = UB9.
Proof. vm_compute. reflexivity. Qed.

Example b_at_10 : runB 10 = UnitOk (hdr_at 10) [mkItem (mkId 1) KQ (DQ q_iii)].
Proof. vm_compute. reflexivity. Qed.

(* No element is admitted, so the deadline condition of V1 is vacuous: the
   stored refusal passes the model part of V1 at every t_r in [9, 100), the
   whole remaining freshness of Π, while every fresh run from 10 gives DQ. *)
Lemma b_v1_whole_freshness : forall tr, 9 <= tr < 100 -> v1b Pi_B UB9 tr = true.
Proof.
  intros tr [L U].
  assert (F : fresh Pi_B tr = true) by (apply andb_true_intro; split;
    [apply Nat.leb_le | apply Nat.ltb_lt]; cbn; lia).
  assert (T : (9 <=? tr) = true) by (apply Nat.leb_le; lia).
  unfold v1b, UB9, hdr_at. cbn [h_ppid h_t]. rewrite F, T. reflexivity.
Qed.

Example b_fresh_runs_admit :
  runB 10 <> UB9 /\ runB 99 = UnitOk (hdr_at 99) [mkItem (mkId 1) KQ (DQ q_iii)].
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

(* ---------- Part C: Deny on [0,10), Allow on [0,100) ---------- *)

Definition Pi_C : Policy :=
  pol [rule 1 AllowRule citation 0 100; rule 2 DenyRule citation 0 10].
Definition runC t := gate_a P0 (mkEnv M3 Pi_C [Pi_C] [] c_w t) (unit_Q b3).
Definition UC9 : Unit := UnitOk (hdr_at 9) [mkItem (mkId 1) KQ (DW permission_denied)].

Example c_denied_then_admitted :
  runC 9 = UC9 /\ runC 10 = UnitOk (hdr_at 10) [mkItem (mkId 1) KQ (DQ q_iii)] /\
  v1b Pi_C UC9 10 = true /\ v1b Pi_C UC9 99 = true /\
  flat (view_t UC9 10) = [WB (Some (mkId 1)) (Some KQ) permission_denied].
Proof. vm_compute. repeat split. Qed.

(* ---------- Part D (control): Allow on [0,100), Deny from 10 ---------- *)

(* The opposite change is caught: the Deny start enters Chg, the Q deadline
   is 10 and V1 rejects the stored unit at 10, so a new gate is required. *)
Definition Pi_D : Policy :=
  pol [rule 1 AllowRule citation 0 100; rule 2 DenyRule citation 10 100].
Definition runD t := gate_a P0 (mkEnv M3 Pi_D [Pi_D] [] c_w t) (unit_Q b3).

Example d_control :
  (exists q, runD 9 = UnitOk (hdr_at 9) [mkItem (mkId 1) KQ (DQ q)] /\ q_vu q = 10 /\
             v1b Pi_D (runD 9) 9 = true /\ v1b Pi_D (runD 9) 10 = false) /\
  runD 10 = UnitOk (hdr_at 10) [mkItem (mkId 1) KQ (DW permission_denied)].
Proof.
  split; [|vm_compute; reflexivity].
  eexists. split; [vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.

(* ---------- The change point is known at t_s = 9 ---------- *)

(* For each refused request, lease at 9 already equals 10: Π itself names the
   moment after which the stored reason may be stale, but Unit has no field
   for it and V1 checks deadlines only of admitted elements. *)
Definition rq_at (rv : nat) (o : Op) (pv : option ProvId) (t : Time) : Req :=
  mkReq (c_subj c_w) (mkId rv) o (c_ter c_w) (c_pur c_w) pv t.
Example refusal_horizon :
  lease Pi_A (rq_at 10 derived_display (Some (mkId 3)) 9) = 10 /\
  lease Pi_B (rq_at 11 citation None 9) = 10 /\
  lease Pi_C (rq_at 11 citation None 9) = 10.
Proof. vm_compute. repeat split. Qed.

(* An objection that the issuer accepts by S8 and the gate passes over, on the witness of NV_sat_b.
   The reviewer 2 may use the protocol 50 for any language and the protocol 51 for the language 9 only.
   The translation is into the language 2. *)
From Stdlib Require Import List Arith Bool String.
From Idris Require Import Types PolicyTypes W2Types InputSpec CodecSpec GateA NonVacuitySpec NonVacuityA
  E0bReview E0bGate E0bCodec CheckAuthority CheckForce CheckStatus CheckGate E0bReach CheckReach
  CheckSignature CheckWitness.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition H := sum_hash.
Definition rv := rv_w H.
Definition report (pr k : nat) (v : Verdict) : Report :=
  let c := mkReportCore (rv_claim rv cc_w) (mkId 2) (mkId pr) (key H k) v 1 40 (mkId 0) in
  mkReport (report_id scheme0 H 1 c) c (signature k (BodyR c)).
Definition a := report 50 2 Accept.
Definition r := report 51 3 Reject.
Definition entry (pr k : nat) (tl : Pat Lang) := mkAuthEntry (mkId 2) (key H k) (mkId pr) tl 0 40 None.
Definition pol := reissue (env_policy (env_i zero)) (mkId 0) [entry 50 2 Any; entry 51 3 (OneOf [mkId 9])].
Definition reg (rows : list Row) := mkRegistry (mkId 0) [] rows.
Definition both := reg [RowR 1 a; RowR 2 r].

Lemma no_key_revoked g k : reg_editors g = [] -> ~ RevK pol g k.
Proof. intros E. apply none_revoked. rewrite E. now intros b [<-|[<-|[]]]. Qed.
(* Both rows join by S8, so the pair is published. *)
Theorem the_issuer_accepts_both : Published scheme0 H 1 rv pol both.
Proof.
  apply (next_row _ _ _ _ _ (reg [RowR 1 a])); [apply (next_row _ _ _ _ _ (reg []))|].
  - now apply no_rows.
  - split; [now intros y []|]. split; [vm_compute; reflexivity|]. split; [now intros w' x []|].
    split; [reflexivity|]. split; [|intros _; split; apply Nat.leb_le; reflexivity].
    eexists. split; [vm_compute; reflexivity|]. split; [split; apply Nat.leb_le; reflexivity|now apply no_key_revoked].
  - split; [intros y [<-|[]]; apply Nat.leb_le; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [intros w' x [E|[]]; injection E as _ <-; discriminate|]. split; [reflexivity|].
    split; [|intro E; discriminate E].
    eexists. split; [vm_compute; reflexivity|]. split; [split; apply Nat.leb_le; reflexivity|now apply no_key_revoked].
Qed.
(* The gate shows Reviewed by the Accept of the reviewer who has rejected this very translation later. *)
Theorem the_gate_shows_reviewed :
  at_b (gate_b P0 rv (with_policy (env_i zero) pol) (Some both) (unit_T one zero)) 1 =
    Some (DTb (with_status tr_w (Reviewed [(mkId 50, repid a)]) 40)) /\
  rc_claim (rep_core r) = rv_claim rv cc_w /\ rc_verdict (rep_core r) = Reject /\
  rc_reviewer (rep_core r) = rc_reviewer (rep_core a) /\ In (RowR 2 r) (reg_rows both).
Proof. split; [vm_compute; reflexivity|]. repeat split. now right; left. Qed.
(* So HELD is false if its last clause is read with the word for a report with Reject or Contested. *)
Definition HELD_read_literally : Prop := forall p pi rv0 cc t V,
  Status p pi rv0 cc t (Admitted_as (Reviewed V)) -> exists g, Has pi rv0 g /\ forall pr id,
    In (pr, id) V <-> exists w rp, repid rp = id /\ rc_proto (rep_core rp) = pr /\
      Listed g (rv_claim p cc) w rp /\ rc_verdict (rep_core rp) = Accept /\
      TrustR p pi g w rp (cc_tlang cc) /\ t < rc_exp (rep_core rp) /\
      ~ (exists w' e, Named g w' e rp /\ KnownE p pi g e rp (cc_tlang cc)) /\
      forall w' x, Listed g (rv_claim p cc) w' x -> rc_verdict (rep_core x) <> Accept ->
        rc_reviewer (rep_core x) = rc_reviewer (rep_core rp) -> w' < w.
Theorem literal_HELD_is_false : ~ HELD_read_literally.
Proof.
  intro HL.
  assert (Status rv pol (Some both) cc_w 2 (Admitted_as (Reviewed [(mkId 50, repid a)]))) as S.
  { apply status_ref. vm_compute. reflexivity. }
  destruct (HL _ _ _ _ _ _ S) as (g & [E _] & I). injection E as <-.
  destruct (proj1 (I _ _) (or_introl eq_refl)) as (w & rp & Id & _ & [L _] & Ac & _ & _ & _ & Last).
  cbn [both reg reg_rows] in L. destruct L as [L|[L|[]]].
  - injection L as <- <-. specialize (Last 2 r).
    assert (2 < 1) as F; [|now apply Nat.ltb_lt in F].
    apply Last; [split; [now right; left|reflexivity]|discriminate|reflexivity].
  - injection L as <- <-. discriminate Ac.
Qed.
Print Assumptions the_issuer_accepts_both.
Print Assumptions the_gate_shows_reviewed.
Print Assumptions literal_HELD_is_false.

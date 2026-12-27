(* NV_b (1) of ../../E0B.md with the time of the issuer. Acc(cc,t) admits an Accept dated after t, and
   the published pair for it holds a row from the future. The equivalence stays true when every row has
   been admitted by t and the Accept is dated not later than t. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec CodecSpec GateA NonVacuityA
  E0bReview E0bGate E0bCodec CheckAuthority CheckForce CheckStatus CheckGate CheckCodec E0bReach CheckReach.
From Idris Require Import AdmissibleA GateASound TextSpec.
Import ListNotations.

Definition By (t : Time) (g : Registry) : Prop := forall x, In x (reg_rows g) -> row_w x <= t.
Theorem reviewed_is_reachable_by_now p rp Hash n e u i tr cc : let s := gp_scheme p in
  Releases p e u i tr cc ->
  ((exists id L g tr' V, let pi' := reissue (env_policy e) id L in
      Published s Hash n rp pi' g /\ Enc (fRegistry s) g /\ By (env_t e) g /\
      at_b (gate_b p rp (with_policy e pi') (Some g) u) i = Some (DTb tr') /\ trb_st tr' = Reviewed V) <->
   exists a, SignedAccept s Hash n rp cc (env_t e) a /\ rc_iss (rep_core a) <= env_t e).
Proof.
  intros s R. split.
  - intros (id & L & g & tr' & V & P & K & B & A & S).
    destruct (reviewed_is_signed p rp _ _ u i tr' V A S) as (tr1 & cc1 & g' & w & a & R1 & E & I & F).
    injection E as <-. destruct F as (Cl & Ac & T & Ok & _).
    assert (WF_Policy s (reissue (env_policy e) id L)) as W.
    { destruct R1 as (h & items & _ & _ & _ & G & _).
      destruct (T4 p _ u h items G) as (sk & _ & (_ & W & _) & _). exact W. }
    destruct (releases_one _ _ _ _ _ _ _ _ R1 (releases_reissued p e u i tr cc id L W R)) as [_ ->].
    destruct (published_is_received _ _ _ _ _ _ P) as [[_ Rows] Wn].
    destruct (Rows _ I) as [Ad _]. specialize (Wn w a I Ac). specialize (B _ I). cbn [row_w] in B.
    exists a. split; [|lia]. split; [split; [exact (report_enc s g w a K I)|now split]|].
    repeat split; try assumption. lia.
  - intros [a [A D]]. assert (bounded_digest s (id_nat (@mkId PolicyTag 0))) as B.
    { unfold bounded_digest, bounded_width. cbn [id_nat].
      apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate. }
    destruct (accept_opens p rp Hash n e u i tr cc a (mkId 0) R A B) as (P & K & Dc).
    exists (mkId 0). do 4 eexists. split; [exact P|]. split; [exact K|].
    split; [now intros x [<-|[]]|]. split; [exact Dc|reflexivity].
Qed.
Print Assumptions reviewed_is_reachable_by_now.

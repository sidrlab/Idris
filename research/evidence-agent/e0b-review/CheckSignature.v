(* NV_b of ../E0B.md without an assumption about E0a: the premise NV-SIG_b, the countermodel KR-03 of
   the old one, and why the owner of a key meets the new one. Not a result of W9. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestAlg ManifestRefl GateA
  NonVacuitySpec NonVacuityA CodecSpec CodecAlg CodecRefl
  E0bReview E0bGate E0bCodec CheckGate CheckAuthority E0bReach CheckReach.
Import ListNotations.
Local Opaque Nat.pow.

(* NV-SIG_b is the last premise: somebody has signed an Accept of cc_w. *)
Theorem NV_b_holds p rp Hash n : 1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p ->
  2 <= gp_nmax p -> (exists a, SignedAccept (gp_scheme p) Hash n rp cc_w t_w a) ->
  exists e g u i tr V, Published (gp_scheme p) Hash n rp (env_policy e) g /\
    Enc (fRegistry (gp_scheme p)) g /\ By (env_t e) g /\
    at_b (gate_b p rp e (Some g) u) i = Some (DTb tr) /\ trb_st tr = Reviewed V.
Proof.
  intros L G D N A. destruct (NV_a_i_releases p L G D N) as (br & bs & bp & R).
  apply (reviewed_is_reachable p rp Hash n _ _ _ _ _ R) in A.
  destruct A as (id & l & g & tr & V & P & K & B & At & S).
  exists (with_policy (env_i br) (reissue (env_policy (env_i br)) id l)), g, (unit_T bs bp), 1, tr, V.
  exact (conj P (conj K (conj B (conj At S)))).
Qed.

(* ---------- KR-03: the only key that signs does not fit the scheme ---------- *)
Definition kr03 (s : Scheme) (claim : CC -> Digest) : ReviewParams :=
  mkReviewParams claim (fun k _ _ => id_nat k =? 2 ^ (8 * hash_bytes s)).
Theorem kr03_meets_the_old_premise s claim : NV_SIG (rv_sig_ok (kr03 s claim)).
Proof. exists (mkId (2 ^ (8 * hash_bytes s))). intro b. exists []. apply Nat.eqb_refl. Qed.
Theorem kr03_is_never_reviewed p claim e rv u i tr V :
  at_b (gate_b p (kr03 (gp_scheme p) claim) e rv u) i = Some (DTb tr) -> trb_st tr <> Reviewed V.
Proof.
  intros A S. destruct (reviewed_is_signed p _ e rv u i tr V A S)
    as (_ & _ & _ & _ & a & _ & _ & _ & _ & _ & _ & Ok & K & _).
  apply Nat.eqb_eq in Ok. unfold bounded_digest, bounded_width in K. rewrite Ok in K. lia.
Qed.
Theorem kr03_has_no_signed_accept s Hash n claim cc t a :
  ~ SignedAccept s Hash n (kr03 s claim) cc t a.
Proof.
  intros [Sg _]. pose proof (signed_fields _ _ _ _ _ Sg) as (_ & _ & _ & K & _).
  destruct Sg as (_ & _ & Ok). apply Nat.eqb_eq in Ok.
  unfold bounded_digest, bounded_width in K. rewrite Ok in K. lia.
Qed.

(* ---------- The signature of ../E0B.md over any correct algorithm ---------- *)
Definition sig_ok_of (s : Scheme) (Hash : Bytes -> Bytes) (n : nat)
    (verify : Bytes -> Bytes -> Bytes -> bool) (k : KeyId) (b : Body) (x : Bytes) : bool :=
  match dec (pPair pBytes pBytes) x with
  | Some (pk, sg) => id_eqb (key_id s Hash n pk) k && verify pk (body_obj s n b) sg
  | None => false end.
Lemma digest_fits s Hash n m v : HashOk s Hash -> bounded_digest s (digestB s Hash n m v).
Proof.
  intro H. unfold digestB, bounded_digest, bounded_width. rewrite <- pow256, <- (H (objB s n m v)).
  apply be_value_bound.
Qed.
(* The address of a policy covers its authorities and not its pid, so the policy of NV_b can carry
   its own address. *)
Definition policy_address s Hash n (pi : Policy) : PolicyId :=
  mkId (digestB s Hash n (Old LPolicy) (tuple (policy_rest s) pi)).
Theorem policy_carries_its_address s Hash n pi L : HashOk s Hash ->
  let id := policy_address s Hash n (reissue pi (mkId 0) L) in
  policy_address s Hash n (reissue pi id L) = id /\ bounded_digest s (id_nat id).
Proof. intro H. split; [reflexivity|now apply digest_fits]. Qed.
(* The owner of a key signs every encodable core that names it. *)
Theorem owner_signs_any_row s Hash n claim verify pk sign : HashOk s Hash ->
  (forall m, verify pk m (sign m) = true) ->
  bounded (length pk) -> (forall m, bounded (length (sig_bytes pk (sign m)))) ->
  let p := mkReviewParams claim (sig_ok_of s Hash n verify) in let k := key_id s Hash n pk in
  bounded_digest s (id_nat k) /\
  (forall c, Enc (fReportCore s) c -> rc_key c = k ->
    exists rp, rep_core rp = c /\ SignedR s Hash n p rp) /\
  (forall c, Enc (fEventCore s) c -> ec_key c = k -> exists e, ev_core e = c /\ SignedE s p e).
Proof.
  intros H V B1 B2 p k.
  assert (forall b, sig_ok_of s Hash n verify k b (sig_bytes pk (sign (body_obj s n b))) = true) as Ok.
  { intro b. unfold sig_ok_of. set (sg := sign (body_obj s n b)).
    assert (bounded (length sg)) as B3.
    { apply Nat.le_lt_trans with (2 := B2 (body_obj s n b)). unfold sig_bytes. cbn [enc fBytes].
      rewrite !length_app, !be_length. unfold sg. lia. }
    assert (dec (pPair pBytes pBytes) (sig_bytes pk sg) = Some (pk, sg)) as ->.
    { pose proof (dec_c1 (fPair fBytes fBytes) (pPair pBytes pBytes)
        (proj1 (laws_pair True _ _ _ _ (laws_bytes True) (laws_bytes True)) Logic.I)
        (pk, sg) (conj B1 B3)) as E. exact E. }
    apply andb_true_iff. split; [now apply id_eqb_spec|apply V]. }
  split; [now apply digest_fits|]. split; intros c E K.
  - exists (mkReport (report_id s Hash n c) c (sig_bytes pk (sign (body_obj s n (BodyR c))))).
    split; [reflexivity|]. specialize (Ok (BodyR c)). rewrite <- K in Ok.
    split; [|split; [reflexivity|exact Ok]].
    split; [now apply digest_fits|]. split; [exact E|apply B2].
  - exists (mkEvent c (sig_bytes pk (sign (body_obj s n (BodyE c))))).
    split; [reflexivity|]. specialize (Ok (BodyE c)). rewrite <- K in Ok.
    split; [split; [exact E|apply B2]|exact Ok].
Qed.
(* So NV-SIG_b holds, with any reviewer and any protocol. *)
Theorem owner_accepts s Hash n claim verify pk sign cc t (who : ReviewerId) (pr : ProtoId) i x (y : Digest) :
  HashOk s Hash -> (forall m, verify pk m (sign m) = true) ->
  bounded (length pk) -> (forall m, bounded (length (sig_bytes pk (sign m)))) ->
  bounded_digest s (id_nat (claim cc)) -> bounded (id_nat (cc_tlang cc)) -> bounded (id_nat who) ->
  bounded_digest s (id_nat pr) -> bounded x -> bounded_digest s (id_nat y) -> i <= t < x ->
  exists a, SignedAccept s Hash n (mkReviewParams claim (sig_ok_of s Hash n verify)) cc t a /\
    rep_core a = mkReportCore (claim cc) (cc_tlang cc) who pr (key_id s Hash n pk) Accept i x y.
Proof.
  intros H V B1 B2 C Lg W P X Y I.
  destruct (owner_signs_any_row s Hash n claim verify pk sign H V B1 B2) as (K & R & _).
  destruct (R (mkReportCore (claim cc) (cc_tlang cc) who pr (key_id s Hash n pk) Accept i x y))
    as (a & E & S).
  - repeat split; try assumption. exact (Nat.lt_trans _ _ _ (Nat.le_lt_trans _ _ _ (proj1 I) (proj2 I)) X).
  - reflexivity.
  - exists a. split; [|exact E]. split; [exact S|]. unfold Accepts. rewrite E. now repeat split.
Qed.

Print Assumptions NV_b_holds.
Print Assumptions kr03_meets_the_old_premise.
Print Assumptions kr03_is_never_reviewed.
Print Assumptions kr03_has_no_signed_accept.
Print Assumptions policy_carries_its_address.
Print Assumptions owner_signs_any_row.
Print Assumptions owner_accepts.

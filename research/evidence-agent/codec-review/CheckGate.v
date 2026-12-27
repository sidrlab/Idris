(* The accepted gate_a with the decoders of ../CODEC.md: EncParams holds, NV_a(i)–(iv)
   apply, the premises and the conclusion of ENC hold on concrete runs. This is
   not a proof of ENC. Commands: README.md. *)
From Stdlib Require Import String Ascii NArith Lia Bool Arith List.
From Idris Require Import Types PolicyTypes W2Types TextSpec ByteAlg ByteRefl GateA
  NonVacuitySpec NonVacuityA CodecTables.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

(* ========== EncParams and ENC are not vacuous ========== *)
(* Soundness of dec: the decoder checks Enc and compares the re-encoded value
   with the input, so the EncParams conditions hold for every input. *)
Lemma beqb_eq : forall x y, beqb x y = true -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y] H; try discriminate; [reflexivity|].
  simpl in H. apply andb_prop in H as [Ha Hx]. apply Nat.eqb_eq in Ha. f_equal; [|now apply IH].
  pose proof (byte_of_nat_roundtrip a) as Ra. pose proof (byte_of_nat_roundtrip b) as Rb.
  rewrite Ha in Ra. congruence.
Qed.
Lemma dec_sound : forall A (F : Fmt A) b v, dec F b = Some v -> ok F v = true /\ enc F v = b.
Proof.
  intros A F b v H. unfold dec in H. destruct (prs F b) as [[w [|]]|]; try discriminate.
  destruct (ok F w && beqb (enc F w) b) eqn:E; [|discriminate]. inversion H; subst.
  apply andb_prop in E as [K E]. split; [exact K|now apply beqb_eq].
Qed.
Lemma nb_bound : forall b, nb b < 256 ^ length b.
Proof.
  induction b as [|x b IH] using rev_ind; [cbn; lia|].
  unfold nb in *. rewrite fold_left_app, length_app. cbn [fold_left length].
  rewrite Nat.add_1_r, Nat.pow_succ_r'. pose proof (byte_nat_bound x). lia.
Qed.
Lemma be_length : forall k n, length (be k n) = k.
Proof. induction k; intro n; cbn [be]; [reflexivity|]. rewrite length_app, IHk. cbn. lia. Qed.
Lemma pow_bits : forall k, 2 ^ (8 * k) = 256 ^ k.
Proof. intro k. rewrite Nat.pow_mul_r. reflexivity. Qed.
Section Gate.
(* Any hash with an output of ℓ bytes. *)
Variable Hash : Bytes -> Bytes.
Hypothesis Hash_length : forall b, length (Hash b) = L.
Definition kid (m : Manifest) : Digest := mkId (nb (Hash (obj "idris:e0:manifest" (fManifest L) m))).
(* parseT reads an external format; for this check it is the encoding of the segments. *)
Definition PC : GateParams :=
  mkGateParams (mkScheme L) 3 gbw0 (dec (fSk L)) (dec (fTP L)) (dec (fList fSeg)) kid.
Theorem PC_EncParams :
  (forall m, bounded_digest (gp_scheme PC) (id_nat (gp_kid PC m))) /\
  (forall b sk, gp_dec_sk PC b = Some sk -> ok (fSk L) sk = true) /\
  (forall b tp, gp_dec_tp PC b = Some tp -> ok (fTP L) tp = true) /\
  (forall b gs, gp_parseT PC b = Some gs -> ok (fList fSeg) gs = true).
Proof.
  split; [|repeat split; intros b v H; exact (proj1 (dec_sound _ _ b v H))].
  intro m. unfold bounded_digest, bounded_width.
  pose proof (nb_bound (Hash (obj "idris:e0:manifest" (fManifest L) m))) as B.
  rewrite Hash_length in B. rewrite pow_bits. exact B.
Qed.
(* NV-DEC holds with the codec, so NV_a(i)–(iv) apply to these parameters. *)
Lemma PC_NV_DEC : NV_DEC PC.
Proof.
  split; [|split].
  - intros x H. exists (enc (fSk L) x). destruct H as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity.
  - exists (enc (fTP L) tp0). vm_compute. reflexivity.
  - exists (enc (fList fSeg) gs0). vm_compute. reflexivity.
Qed.
Theorem PC_releases : NV_a_i_at PC /\ NV_a_ii_at PC /\ NV_a_iii_at PC /\ NV_a_iv_at PC.
Proof.
  assert (S : 1 <= hash_bytes (gp_scheme PC)) by (apply Nat.leb_le; reflexivity).
  assert (N : 2 <= gp_nmax PC) by (apply Nat.leb_le; reflexivity).
  assert (G : NV_GB PC) by exact P0_NV_GB. assert (R : NV_FR PC) by exact P0_NV_FR.
  pose proof PC_NV_DEC as D.
  exact (conj (NV_a_i_holds PC S G D N) (conj (NV_a_ii_holds PC S G D N)
    (conj (NV_a_iii_holds PC S G D N R) (NV_a_iv_holds PC S G D N)))).
Qed.
End Gate.

(* The premises of ENC and its conclusion on the four W7 witnesses, on a refused
   skeleton and on a unit with DQ, DT and DW together. The toy hash stands for Hash. *)
Definition toy_hash (b : Bytes) : Bytes :=
  be L (N.to_nat (fold_left (fun a x => (a * 31 + N.of_nat (byte_nat x) + 7) mod 65521) b 1)%N).
Lemma toy_hash_length : forall b, length (toy_hash b) = L.
Proof. intro b. unfold toy_hash. apply be_length. Qed.
Definition PT := PC toy_hash.
Definition br := enc (fList fSeg) gs0.
Definition bp := enc (fTP L) tp0.
Definition sk_mixed : Sk := mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 1 (Some (mkPageRequest (mkId 40) false));
  ST (mkId 2) (mkId 1); SX (mkId 3) 99 (bs [120])].
Definition sk_held : Sk := mkSk (mkId 1) [SQ (mkId 1) (mkId 9) 0 1 None; ST (mkId 2) (mkId 1)].
Definition runs : list (Env * RawUnit) :=
  [(env_i br, unit_T (enc (fSk L) sk1) bp); (env_ii br, unit_T (enc (fSk L) sk2) bp);
   (env_iii, unit_Q (enc (fSk L) sk3)); (env_iv, unit_Q (enc (fSk L) sk4));
   (env_ii br, unit_T (enc (fSk L) sk_mixed) bp); (env_ii br, unit_T (enc (fSk L) sk_held) bp);
   (env_i br, unit_Q [])].
Definition ok_inputs (x : Env * RawUnit) : bool :=
  let (e, u) := x in
  ok (fManifest L) (env_m e) && ok (fPolicy L) (env_policy e) &&
  ok (fList (fPolicy L)) (env_h e) && ok (fList (fRecord L)) (env_o e) &&
  ok (fContext L) (env_c e) && ok u64 (env_t e) && ok fRaw u.
Definition out (x : Env * RawUnit) : Unit := let (e, u) := x in gate_a PT e u.
Definition shape (u : Unit) : list nat :=   (* 0 DQ, 1 DT, 2 DW; 9 UnitW *)
  match u with
  | UnitOk _ l => map (fun i => match item_dec i with DQ _ => 0 | DT _ => 1 | DW _ => 2 end) l
  | UnitW _ => [9]
  end.
Example enc_premises : forallb ok_inputs runs = true.
Proof. vm_compute. reflexivity. Qed.
Example enc_conclusion : forallb (fun x => ok (fUnit L) (out x)) runs = true.
Proof. vm_compute. reflexivity. Qed.
Example enc_shapes : map (fun x => shape (out x)) runs =
  [[0; 1]; [0; 1]; [0]; [0]; [0; 1; 2]; [2; 2]; [9]].
Proof. vm_compute. reflexivity. Qed.
Example enc_roundtrip :
  forallb (fun x => match dec (fUnit L) (enc (fUnit L) (out x)) with
    | Some v => beqb (enc (fUnit L) v) (enc (fUnit L) (out x)) | None => false end) runs = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------- Assumptions ---------- *)
Print Assumptions beqb_eq.
Print Assumptions dec_sound.
Print Assumptions nb_bound.
Print Assumptions be_length.
Print Assumptions pow_bits.
Print Assumptions PC_EncParams.
Print Assumptions PC_NV_DEC.
Print Assumptions PC_releases.
Print Assumptions toy_hash_length.
Print Assumptions enc_premises.
Print Assumptions enc_conclusion.
Print Assumptions enc_shapes.
Print Assumptions enc_roundtrip.

(* Not a module: the five lemmas of CodecRefl about be and be_value, stated as
   there, for the least significant byte first. With them C1–C4 hold for this
   mutant, so only C5 rejects it. *)
Lemma be_length k : forall n, length (be k n) = k.
Proof. induction k; intro n; cbn [be length]; [reflexivity|]. now rewrite IHk. Qed.
Lemma be_value_be k : forall n, n < 256 ^ k -> be_value (be k n) = n.
Proof.
  induction k; intros n H.
  - rewrite Nat.pow_0_r in H. assert (n = 0) by lia. now subst.
  - cbn [be]. change (be_value (be k (n / 256)) * 256 + byte_nat (byte n) = n).
    rewrite byte_val, IHk.
    + pose proof (Nat.div_mod_eq n 256). lia.
    + apply Nat.Div0.div_lt_upper_bound. rewrite Nat.pow_succ_r' in H. lia.
Qed.
Lemma be_value_bound h : be_value h < 256 ^ length h.
Proof.
  induction h as [|b h IH]; [cbn; rewrite Nat.pow_0_r; lia|].
  change (be_value h * 256 + byte_nat b < 256 ^ S (length h)). rewrite Nat.pow_succ_r'.
  pose proof (byte_nat_bound b). lia.
Qed.
Lemma be_be_value h : be (length h) (be_value h) = h.
Proof.
  induction h as [|b h IH]; [reflexivity|]. cbn [length be].
  change (be_value (b :: h)) with (be_value h * 256 + byte_nat b). f_equal.
  - now rewrite byte_add.
  - rewrite Nat.div_add_l, Nat.div_small, Nat.add_0_r by (discriminate || apply byte_nat_bound).
    exact IH.
Qed.

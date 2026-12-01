(* A1-r5 §13.5, L10.3, stated under K1 alone. *)
From Stdlib Require Import List Bool.
From Idris Require Import Types ManifestSpec ManifestAlg ManifestRefl.

Theorem L10_3 : forall m ev e, K1 m ->
  lookup ev m = Some e <->
  In e (entries m) /\ eid e = ev /\
  (forall e', In e' (entries m) -> eid e' = ev -> e' = e).
Proof.
  intros m ev e [Hentries _]. unfold lookup. split.
  - intro H. apply find_some in H. destruct H as [I E]. apply id_eqb_spec in E.
    split; [exact I|]. split; [congruence|].
    intros e' I' E'. eapply nodup_map_unique; eauto; congruence.
  - intros (I & E & U).
    destruct (find (fun x => id_eqb ev (eid x)) (entries m)) as [e'|] eqn:H.
    + apply find_some in H. destruct H as [I' E']. apply id_eqb_spec in E'.
      f_equal. apply U; congruence.
    + apply find_none with (x := e) in H; [|exact I].
      rewrite E in H. assert (id_eqb ev ev = true) by (apply id_eqb_spec; reflexivity).
      congruence.
Qed.

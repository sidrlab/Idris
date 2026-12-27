(* One string for review-note and review-key: the text U+0061 and the byte 61 have one object.
   change CodecSpecB
   - "idris:e0b:review-key"
   + "idris:e0b:review-note"
   target TheoremsEncB labels_b_distinct *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec CodecSpec TheoremsCodec CodecSpecB.
Import ListNotations.
Lemma one_object {A B} (F : Format A) (G : Format B) v w n d : enc F v = enc G w ->
  enc (fObj n d F) v = enc (fObj n d G) w.
Proof. intro E. unfold fObj. cbn [enc]. now rewrite E. Qed.
Lemma the_bytes : enc fText [97] = enc fBytes [byte 97].
Proof. vm_compute. reflexivity. Qed.
Lemma the_text_a : Enc fText [97].
Proof.
  split; [constructor; [split|constructor]|apply small_u64, Nat.leb_le; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
  - intros [L _]. apply Nat.leb_le in L. vm_compute in L. discriminate L.
Qed.
Theorem refuted : forall s n, ~ C4_codecB s n.
Proof.
  intros s n H. assert (E : existT LabelTyB LNote [97] = existT LabelTyB LKey [byte 97]).
  { apply H; [exact the_text_a|apply small_u64, Nat.leb_le; reflexivity|exact (one_object _ _ _ _ _ _ the_bytes)]. }
  apply (f_equal (fun x => match projT1 x with LNote => true | _ => false end)) in E. discriminate E.
Qed.
Print Assumptions refuted.

(* The CC of a translation leaves out the text of the source.
   change ReviewSpec
   - (q_len q) (q_txt q)
   + (q_len q) []
   target TheoremsForce BIND *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ExamplesA ReviewSpec Common.
Import ListNotations.
Theorem refuted : ~ BIND.
Proof.
  intro H. specialize (H (quote_of (mkId 1) 0 1 [1576]) call1 [] (quote_of (mkId 1) 0 1 [1577]) call1 [] eq_refl).
  destruct H as (A & B & C). first [discriminate A|discriminate B|discriminate C].
Qed.
Print Assumptions refuted.

(* The CC of a translation leaves out the language.
   change ReviewSpec
   - (rec_tlang r) gs
   + (mkId 0) gs
   target TheoremsForce BIND *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ExamplesA ReviewSpec Common.
Import ListNotations.
Theorem refuted : ~ BIND.
Proof.
  intro H. specialize (H (quote_of (mkId 1) 0 1 [1576]) call1 [] (quote_of (mkId 1) 0 1 [1576]) (call_of (mkId 5) (mkId 1) (mkId 7) None) [] eq_refl).
  destruct H as (A & B & C). first [discriminate A|discriminate B|discriminate C].
Qed.
Print Assumptions refuted.

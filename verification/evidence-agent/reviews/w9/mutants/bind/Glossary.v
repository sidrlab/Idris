(* The CC of a translation leaves out the glossary.
   change ReviewSpec
   - (rec_mver r) (rec_gl r)
   + (rec_mver r) None
   target TheoremsForce BIND *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ExamplesA ReviewSpec Common.
Import ListNotations.
Theorem refuted : ~ BIND.
Proof.
  intro H. specialize (H (quote_of (mkId 1) 0 1 [1576]) call1 [] (quote_of (mkId 1) 0 1 [1576]) (call_of (mkId 4) (mkId 1) (mkId 7) (Some (mkId 13))) [] eq_refl).
  destruct H as (A & B & C). first [discriminate A|discriminate B|discriminate C].
Qed.
Print Assumptions refuted.

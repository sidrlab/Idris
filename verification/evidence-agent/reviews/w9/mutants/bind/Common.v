(* W9 mutants of canonT: BIND and pairs of translations that differ in one field of CC. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ExamplesA ReviewSpec.
Import ListNotations.
(* The theorem BIND of TheoremsForce. *)
Definition BIND : Prop := forall q1 r1 g1 q2 r2 g2, canonT q1 r1 g1 = canonT q2 r2 g2 ->
  (q_rev q1, q_aoff q1, q_len q1, q_txt q1) = (q_rev q2, q_aoff q2, q_len q2, q_txt q2) /\
  (rec_tlang r1, rec_prov r1, rec_mver r1, rec_gl r1) =
  (rec_tlang r2, rec_prov r2, rec_mver r2, rec_gl r2) /\ g1 = g2.
Definition quote_of (rev : RevId) (off len : nat) (txt : Text) : QuoteOut := let q := quote0 verified0 28 in
  mkQuote (q_pid q) txt (q_ev q) (q_off q) len rev (q_obj q) (q_orig q) off (q_kid q) (q_ppid q) (q_page q)
    (q_vu q).
Definition call_of (l : Lang) (pr : ProvId) (mv : ModelVer) (gl : option Digest) : PepRecord :=
  let r := record0 in mkPepRecord (rec_id r) (rec_op r) (rec_subj r) (rec_obj r) (rec_ter r) (rec_pur r)
    (rec_aoff r) (rec_len r) l gl pr mv (rec_reqd r) (rec_resp r) (rec_top r) (rec_ppid r).
Definition call1 : PepRecord := call_of (mkId 4) (mkId 1) (mkId 7) None.

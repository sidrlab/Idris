(* W11. The laws of CodecSpec for the scheme σ. The reader with the remainder is
   prs of CodecTypesAlg, the reader of a whole string is dec over the same prs. *)
From Idris Require Import Types CodecSpec CodecAlg CodecTypesAlg CodecRefl CodecTypesRefl.

(* ---------- C1 ---------- *)
(* The encoding of a value of Enc is read back whatever follows it. *)
Theorem C1r_holds : forall s, C1r_codec s (prs s).
Proof. intros s t. exact (proj1 (laws_all s t)). Qed.
Theorem C1_holds : forall s, C1_codec s (fun t => dec (prs s t)).
Proof. intros s t H. now apply dec_c1, C1r_holds. Qed.

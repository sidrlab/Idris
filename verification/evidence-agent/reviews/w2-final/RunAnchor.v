(* Independent characterization of the first element of each maximal run. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types GenericSpec PageSpec.
Import ListNotations.

Fixpoint following_run_starts (prev : PageIdx) (xs : list PageIdx) : list PageIdx :=
  match xs with
  | [] => []
  | x :: tail =>
      if Nat.eq_dec (id_nat prev) (id_nat x)
      then following_run_starts x tail
      else x :: following_run_starts x tail
  end.

Theorem compress_pages_run_starts : forall xs,
  compress_pages xs =
    match xs with [] => [] | p :: tail => p :: following_run_starts p tail end.
Proof.
  assert (step : forall tail p,
    compress_pages (p :: tail) = p :: following_run_starts p tail).
  { induction tail as [|x xs IH]; intros [p]; [reflexivity|].
    destruct x as [x].
    change ((if p =? x then compress_pages (mkId x :: xs)
      else mkId p :: compress_pages (mkId x :: xs)) =
      mkId p :: following_run_starts (mkId p) (mkId x :: xs)).
    rewrite IH. cbn [following_run_starts id_nat].
    destruct (Nat.eq_dec p x) as [E|E].
    - subst. now rewrite Nat.eqb_refl.
    - now rewrite (proj2 (Nat.eqb_neq p x) E). }
  intros [|p tail]; [reflexivity|apply step].
Qed.

(* A1-r5 §§6–7. The reference condition is indexed into the original skeleton. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types W2Types TextSpec.
Definition pid (s : SItem) : PropId :=
  match s with SQ p _ _ _ _ | ST p _ | SX p _ _ => p end.
Definition kind (s : SItem) : Kind :=
  match s with SQ _ _ _ _ _ => KQ | ST _ qr => KT qr | SX _ tag _ => KX tag end.
Definition WF_c (sigma : Scheme) (c : RequestContext) : Prop :=
  bounded (id_nat (c_subj c)) /\ bounded (id_nat (c_ter c)) /\
  bounded (id_nat (c_pur c)) /\ bounded (id_nat (c_loc c)) /\
  match c_sel c with None => True | Some rv => bounded_digest sigma (id_nat rv) end.
Definition bounded_item (sigma : Scheme) (s : SItem) : Prop :=
  bounded (id_nat (pid s)) /\
  match s with
  | SQ _ ev off len preq =>
      bounded_digest sigma (id_nat ev) /\ bounded off /\ bounded len /\
      match preq with None => True | Some p => bounded_digest sigma (id_nat (requested_fac p)) end
  | ST _ qr => bounded (id_nat qr)
  | SX _ tag body => bounded tag /\ bounded (length body)
  end.
Definition EarlierQ (xs : list SItem) : Prop :=
  forall i p qr, nth_error xs i = Some (ST p qr) ->
    exists j ev off len preq, j < i /\ nth_error xs j = Some (SQ qr ev off len preq).
Definition WF_unit (sigma : Scheme) (nmax : nat) (sk : Sk) : Prop :=
  NoDup (map pid (sk_items sk)) /\ length (sk_items sk) <= nmax /\
  (bounded (id_nat (sk_uid sk)) /\ bounded (length (sk_items sk)) /\
    Forall (bounded_item sigma) (sk_items sk)) /\ EarlierQ (sk_items sk).

(* Count multiplicity on keys, including exact duplicate rows. *)
Definition id_eq_dec {tag} (x y : Id tag) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition key_count {A tag} (key : A -> Id tag) (x : Id tag) (xs : list A) : nat :=
  count_occ id_eq_dec (map key xs) x.

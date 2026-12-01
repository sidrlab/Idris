From Stdlib Require Import List Arith Bool.
From Idris Require Import Types W2Types ManifestAlg InputSpec.
Definition wf_c (sigma : Scheme) (c : RequestContext) : bool :=
  num_b (id_nat (c_subj c)) && (num_b (id_nat (c_ter c)) &&
  (num_b (id_nat (c_pur c)) && (num_b (id_nat (c_loc c)) &&
  opt_b (fun rv => dig_b sigma (id_nat rv)) (c_sel c)))).
Definition bounded_itemb (sigma : Scheme) (s : SItem) : bool :=
  num_b (id_nat (pid s)) &&
  match s with
  | SQ _ ev off len preq =>
      dig_b sigma (id_nat ev) && (num_b off && (num_b len &&
       opt_b (fun p => dig_b sigma (id_nat (requested_fac p))) preq))
  | ST _ qr => num_b (id_nat qr)
  | SX _ tag body => num_b tag && num_b (length body)
  end.
Definition is_q (qr : PropId) (s : SItem) : bool :=
  match s with SQ p _ _ _ _ => id_eqb p qr | _ => false end.
Definition earlier_qb (xs : list SItem) (i : nat) : bool :=
  match nth_error xs i with
  | Some (ST _ qr) => existsb (is_q qr) (firstn i xs)
  | _ => true
  end.
Definition wf_unit (sigma : Scheme) (nmax : nat) (sk : Sk) : bool :=
  let xs := sk_items sk in
  nodupb id_eqb (map pid xs) && ((length xs <=? nmax) &&
  ((num_b (id_nat (sk_uid sk)) && (num_b (length xs) &&
    forallb (bounded_itemb sigma) xs)) &&
   forallb (earlier_qb xs) (seq 0 (length xs)))).

Definition select_key {A tag} (key : A -> Id tag) (x : Id tag) (xs : list A) :=
  filter (fun a => id_eqb (key a) x) xs.
Definition payload_rows (p : PropId) (xs : Payload) := select_key fst p xs.
Definition record_rows (r : RecId) (xs : list PepRecord) := select_key rec_id r xs.

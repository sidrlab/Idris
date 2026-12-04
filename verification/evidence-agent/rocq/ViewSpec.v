(* Frozen A1-r5 §12.2: the observable semantics view (Decision §8.8; AV-11).
   Specification layer: no algorithm, reflection or gate modules. The only
   computation besides the §12.2 functions is the decision of the §4.3
   predicate inline_safe that the boolean field inl of QB needs.
   Naming. The type Block and the value Block of the field iso cannot share a
   name in Rocq: the value is IsoBlock. The constructors QB and TB carry the
   records QBlock and TBlock, whose fields keep the §12.2 order; the functions
   QB(q) and TB(τ) of §12.2 are QB (QB_of q) and TB (TB_of τ). Fields fixed by
   §12.2 (label := FoundFragment, iso := Block) have one-value types. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From Idris Require Import Types PolicyTypes W2Types BoundarySpec InputSpec.
Import ListNotations.

(* Decision of inline_safe(x) = isolate_balanced(x) ∧ ¬has_B(x), §4.3, built on
   the predicate itself, so inl = true holds exactly when inline_safe holds. *)
Definition prefixes_nonneg (n : Z) (x : Text) : Prop :=
  forall y, prefix y x -> (0 <= n + delta_sum y)%Z.

Lemma prefixes_nonneg_nil : forall n, prefixes_nonneg n [] <-> (0 <= n)%Z.
Proof.
  intro n. split.
  - intro P. specialize (P [] (ex_intro _ [] eq_refl)). cbn in P. lia.
  - intros H y (z & E). destruct y as [|c y]; [cbn; lia|discriminate E].
Qed.

Lemma prefixes_nonneg_cons : forall n c cs,
  prefixes_nonneg n (c :: cs) <-> (0 <= n)%Z /\ prefixes_nonneg (n + delta c) cs.
Proof.
  intros n c cs. split.
  - intro P. split.
    + specialize (P [] (ex_intro _ (c :: cs) eq_refl)). cbn in P. lia.
    + intros y (z & E). specialize (P (c :: y) (ex_intro _ z (f_equal (cons c) E))).
      cbn in P. lia.
  - intros (H & P) y (z & E). destruct y as [|d y]; [cbn; lia|].
    injection E as <- E. specialize (P y (ex_intro _ z E)). cbn. lia.
Qed.

Fixpoint prefixes_nonneg_dec (x : Text) :
    forall n, {prefixes_nonneg n x} + {~ prefixes_nonneg n x} :=
  match x with
  | [] => fun n =>
      match Z_le_dec 0 n with
      | left H => left (proj2 (prefixes_nonneg_nil n) H)
      | right H => right (fun P => H (proj1 (prefixes_nonneg_nil n) P))
      end
  | c :: cs => fun n =>
      match Z_le_dec 0 n with
      | left H =>
          match prefixes_nonneg_dec cs (n + delta c) with
          | left P => left (proj2 (prefixes_nonneg_cons n c cs) (conj H P))
          | right P => right (fun Q => P (proj2 (proj1 (prefixes_nonneg_cons n c cs) Q)))
          end
      | right H => right (fun Q => H (proj1 (proj1 (prefixes_nonneg_cons n c cs) Q)))
      end
  end.

Lemma isolate_balanced_iff : forall x,
  isolate_balanced x <-> prefixes_nonneg 0 x /\ delta_sum x = 0%Z.
Proof.
  intro x. unfold isolate_balanced, prefixes_nonneg. split.
  - intros (P & E). split; [intros y Y; specialize (P y Y); lia|exact E].
  - intros (P & E). split; [intros y Y; specialize (P y Y); lia|exact E].
Qed.

Lemma has_B_cons : forall c cs, has_B (c :: cs) <->
  In c (10 :: 13 :: 28 :: 29 :: 30 :: 133 :: 8233 :: nil) \/ has_B cs.
Proof.
  intros c cs. unfold has_B. split.
  - intros (d & [<-|D] & B); [left; exact B|right; exists d; exact (conj D B)].
  - intros [B|(d & D & B)].
    + exists c. split; [left; reflexivity|exact B].
    + exists d. split; [right; exact D|exact B].
Qed.

Fixpoint has_B_dec (x : Text) : {has_B x} + {~ has_B x} :=
  match x with
  | [] => right (fun H => match H with ex_intro _ _ (conj D _) => D end)
  | c :: cs =>
      match in_dec Nat.eq_dec c (10 :: 13 :: 28 :: 29 :: 30 :: 133 :: 8233 :: nil) with
      | left B => left (proj2 (has_B_cons c cs) (or_introl B))
      | right B =>
          match has_B_dec cs with
          | left H => left (proj2 (has_B_cons c cs) (or_intror H))
          | right H => right (fun Q =>
              match proj1 (has_B_cons c cs) Q with
              | or_introl X => B X
              | or_intror X => H X
              end)
          end
      end
  end.

Definition inline_safe_dec (x : Text) : {inline_safe x} + {~ inline_safe x}.
Proof.
  unfold inline_safe.
  destruct (prefixes_nonneg_dec x 0) as [P|P];
    [|right; intros (Q & _); exact (P (proj1 (proj1 (isolate_balanced_iff x) Q)))].
  destruct (Z.eq_dec (delta_sum x) 0) as [E|E];
    [|right; intros (Q & _); exact (E (proj2 (proj1 (isolate_balanced_iff x) Q)))].
  destruct (has_B_dec x) as [B|B];
    [right; intros (_ & Q); exact (Q B)|].
  left. exact (conj (proj2 (isolate_balanced_iff x) (conj P E)) B).
Defined.

Definition inl_of (x : Text) : bool := if inline_safe_dec x then true else false.

Lemma inl_of_spec : forall x, inl_of x = true <-> inline_safe x.
Proof.
  intro x. unfold inl_of. destruct (inline_safe_dec x) as [H|H]; split; intro K;
    solve [exact H | reflexivity | discriminate K | contradiction].
Qed.

(* Block, TLabel, Group. *)
Inductive QLabel := FoundFragment.
Inductive Iso := IsoBlock.
Inductive TLabel := MachineUnreviewed | ReviewedBy (protos : list ProtoId).

Record QBlock := mkQBlock {
  qb_pid : PropId; qb_txt : Text; qb_rev : RevId; qb_obj : ObjId;
  qb_orig : OriginId; qb_aoff : nat; qb_len : nat; qb_page : PageSt;
  qb_vu : Time; qb_label : QLabel; qb_iso : Iso; qb_inl : bool
}.
Record TBlock := mkTBlock {
  tb_pid : PropId; tb_qref : PropId; tb_tlang : Lang; tb_segs : list Seg;
  tb_label : TLabel; tb_prov : ProvId; tb_mver : ModelVer; tb_gl : option Digest;
  tb_vu : Time; tb_iso : Iso
}.
Inductive Block :=
| QB (b : QBlock)
| TB (b : TBlock)
| WB (pid : option PropId) (k : option Kind) (why : Reason)
| XB (pid : PropId) (k : Kind).
Record Group := mkGroup { head : Block; tail : list Block }.
Definition View : Type := (option Header * list Group)%type.

(* QB(q), TB(τ), lab, blk. *)
Definition QB_of (q : QuoteOut) : QBlock :=
  mkQBlock (q_pid q) (q_txt q) (q_rev q) (q_obj q) (q_orig q) (q_aoff q) (q_len q)
    (q_page q) (q_vu q) FoundFragment IsoBlock (inl_of (q_txt q)).
(* TSt_a = {Unreviewed}; lab(Reviewed V) := ReviewedBy(map fst V) is E0b. *)
Definition lab (st : TStA) : TLabel :=
  match st with Unreviewed => MachineUnreviewed end.
Definition TB_of (tr : TransOut) : TBlock :=
  mkTBlock (tr_pid tr) (tr_qref tr) (tr_tlang tr) (tr_segs tr) (lab (tr_st tr))
    (tr_prov tr) (tr_mver tr) (tr_gl tr) (tr_vu tr) IsoBlock.
Definition blk (i : Item) : Block :=
  match item_dec i with
  | DQ q => QB (QB_of q)
  | DT tr => TB (TB_of tr)
  | DW w => WB (Some (item_pid i)) (Some (item_kind i)) w
  end.

(* view: one group per Q or X element in order; its tail holds the blocks of the
   elements j with j.κ = KT i.pid in order. view_with takes the block function,
   so view_t below is view with every block replaced, and nothing else. *)
Definition is_head (i : Item) : bool :=
  match item_kind i with KQ | KX _ => true | KT _ => false end.
Definition refers_to (p : PropId) (j : Item) : bool :=
  match item_kind j with
  | KT qr => if id_eq_dec qr p then true else false
  | _ => false
  end.
Definition view_with (b : Item -> Block) (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items =>
      (Some h, map (fun i => mkGroup (b i) (map b (filter (refers_to (item_pid i)) items)))
                   (filter is_head items))
  end.
Definition view (U : Unit) : View := view_with blk U.
Definition flat (v : View) : list Block :=
  concat (map (fun g => head g :: tail g) (snd v)).

(* view_t(U, t_d): each QB or TB block with vu ≤ t_d becomes XB⟨pid, κ⟩ of its
   element; WB blocks stay. *)
Definition blk_t (td : Time) (i : Item) : Block :=
  match blk i with
  | QB b => if qb_vu b <=? td then XB (item_pid i) (item_kind i) else QB b
  | TB b => if tb_vu b <=? td then XB (item_pid i) (item_kind i) else TB b
  | WB _ _ _ | XB _ _ => blk i
  end.
Definition view_t (U : Unit) (td : Time) : View := view_with (blk_t td) U.

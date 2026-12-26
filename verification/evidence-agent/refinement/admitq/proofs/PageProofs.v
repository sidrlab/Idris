(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: proofs of the goals Pag of GoalsAdmitQ.v about page_* of gen/.
   Both goals speak of one call of cover, and each needs that the whole call returns, so they
   are proved together. As in PolicyProofs.v, the arguments about what the mutants change stand
   inside that theorem: page_at for Pag1, live for Pag2. The lemmas before it take what they
   need of these two functions as a premise. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types GenericSpec GenericAlg GenericRefl OrderInstances ManifestAlg ManifestRefl
  PolicyTypes PolicyAlg PageSpec PageAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs QuoteEndProofs ReprAdmitQ ReprAdmitQProofs GoalsAdmitQ Loops
  PolicyProofs.

(*** Positions *)

(* None of checked_sub: the difference is negative. *)
Lemma checked_sub_num (x y : u64) :
  match U64_checked_sub x y with
  | Some z => num y + num z = num x
  | None => num x < num y
  end.
Proof.
  pose proof (mk_scalar_spec U64 (to_Z x - to_Z y)) as M. unfold U64_checked_sub.
  pose proof (to_Z_bounds x) as X. pose proof (num_Z x) as Nx. pose proof (num_Z y) as Ny.
  pose proof (to_Z_bounds y) as Y.
  destruct (mk_scalar U64 (to_Z x - to_Z y)) as [z|e].
  - pose proof (num_Z z) as Nz. lia.
  - lia.
Qed.

Lemma contains off len p :
  page_contains off len p = Ok (PageAlg.spanb (num off) (num len) (num p)).
Proof.
  unfold page_contains, PageAlg.spanb. cbv zeta. pose proof (checked_sub_num p off) as D.
  destruct (U64_checked_sub p off) as [d|]; f_equal.
  - rewrite num_ltb. apply eq_true_iff_eq.
    rewrite andb_true_iff, Nat.leb_le, !Nat.ltb_lt. lia.
  - symmetry. apply andb_false_iff. left. apply Nat.leb_gt. exact D.
Qed.

(* The span is not empty: that is where Rust and the model test the same. *)
Lemma overlaps a (start stop : u64) : num start < num stop ->
  page_overlaps a.(manifest_Anchor_off) a.(manifest_Anchor_len) start stop =
    Ok (PageAlg.overlapsb (num start) (num stop - num start) (absA a)).
Proof.
  intro Span. unfold page_overlaps, PageAlg.overlapsb. cbn [absA Types.aoff Types.alen].
  rewrite contains, num_leb, !num_ltb. change (num 0%u64) with 0. unfold PageAlg.spanb.
  destruct (Nat.leb_spec (num a.(manifest_Anchor_off)) (num start)) as [L|L];
    [|destruct (Nat.ltb_spec (num a.(manifest_Anchor_off)) (num stop)) as [B|B]];
    f_equal; apply eq_true_iff_eq;
    rewrite ?andb_true_iff, ?Nat.leb_le, ?Nat.ltb_lt; [lia|lia|].
  split; [discriminate|lia].
Qed.

(*** The pieces *)

(* What Rust keeps of an Anchor. *)
Definition piece (a : manifest_Anchor_t) : page_Piece_t := {|
  page_Piece_aid := a.(manifest_Anchor_aid);
  page_Piece_off := a.(manifest_Anchor_off);
  page_Piece_len := a.(manifest_Anchor_len);
  page_Piece_page := a.(manifest_Anchor_page);
|}.

(* The Anchors of the set As, as Rust has them. *)
Definition kept (pi : policy_Policy_t) (t : idris_core_Time_t) (rev : idris_core_RevId_t)
  (fac : idris_core_FacId_t) (start stop : u64) :
  list manifest_Anchor_t -> list manifest_Anchor_t :=
  filter (fun a => PageAlg.liveb (absP pi) (num t) (absDigest rev) (absDigest fac) (absA a) &&
    PageAlg.overlapsb (num start) (num stop - num start) (absA a)).

Lemma kept_intersecting m pi t rev fac start stop :
  PageAlg.intersecting (absM m) (absP pi) (num t) (absDigest rev) (absDigest fac)
    (num start) (num stop - num start) =
  map absA (kept pi t rev fac start stop (alloc_vec_Vec_to_list m.(manifest_Manifest_anchors))).
Proof.
  unfold PageAlg.intersecting, kept. cbn [absM Types.anchors].
  induction (alloc_vec_Vec_to_list m.(manifest_Manifest_anchors)) as [|a l IH]; [reflexivity|].
  cbn [map filter]. rewrite IH. destruct (_ && _); reflexivity.
Qed.

Lemma kept_length pi t rev fac start stop l : length (kept pi t rev fac start stop l) <= length l.
Proof. apply filter_length_le. Qed.

(* A push returns while the length stays a possible one. *)
Lemma push_returns {T} (v : alloc_vec_Vec T) x : (Z.of_nat (S (vlen v)) <= usize_max)%Z ->
  exists w, alloc_vec_Vec_push v x = Ok w /\
    alloc_vec_Vec_to_list w = alloc_vec_Vec_to_list v ++ [x].
Proof.
  intro L. unfold vlen in L.
  assert (F : fits_usize (alloc_vec_Vec_to_list v ++ [x]) = true)
    by (unfold fits_usize; rewrite Z.leb_le, length_app; cbn [length]; lia).
  exists (exist _ _ F : alloc_vec_Vec T). split; [|reflexivity]. apply push_ok. reflexivity.
Qed.

Lemma vlen_push {T} (v w : alloc_vec_Vec T) x :
  alloc_vec_Vec_to_list w = alloc_vec_Vec_to_list v ++ [x] -> vlen w = S (vlen v).
Proof. intro H. unfold vlen. rewrite H, length_app. cbn [length]. lia. Qed.

Lemma cover_pieces pi t rev fac start stop : num start < num stop ->
  (forall k a, S (vlen pi.(policy_Policy_rva)) <= k -> page_live k a pi t rev fac =
    Ok (PageAlg.liveb (absP pi) (num t) (absDigest rev) (absDigest fac) (absA a))) ->
  forall l out, (Z.of_nat (vlen out + length l) <= usize_max)%Z -> exists v,
    alloc_vec_Vec_to_list v =
      alloc_vec_Vec_to_list out ++ map piece (kept pi t rev fac start stop l) /\
    forall k, 2 + length l + vlen pi.(policy_Policy_rva) <= k ->
      page_cover_loop k l pi t rev fac start stop out = Ok v.
Proof.
  intros Span Live. induction l as [|a l IH]; intros out Fits; cbn [length] in Fits.
  - exists out. split; [symmetry; apply app_nil_r|]. intros [|k] K; [inversion K|reflexivity].
  - assert (Step : forall k, 2 + length (a :: l) + vlen pi.(policy_Policy_rva) <= S k ->
      page_cover_loop (S k) (a :: l) pi t rev fac start stop out =
      if PageAlg.liveb (absP pi) (num t) (absDigest rev) (absDigest fac) (absA a) &&
        PageAlg.overlapsb (num start) (num stop - num start) (absA a)
      then out1 <- alloc_vec_Vec_push out (piece a);
        page_cover_loop k l pi t rev fac start stop out1
      else page_cover_loop k l pi t rev fac start stop out).
    { intros k K. cbn [length] in K.
      change (page_cover_loop (S k) (a :: l) pi t rev fac start stop out) with
        (b <- page_live k a pi t rev fac;
         if b then
           b1 <- page_overlaps a.(manifest_Anchor_off) a.(manifest_Anchor_len) start stop;
           if b1 then
             out1 <- alloc_vec_Vec_push out (piece a);
             page_cover_loop k l pi t rev fac start stop out1
           else page_cover_loop k l pi t rev fac start stop out
         else page_cover_loop k l pi t rev fac start stop out).
      rewrite Live, overlaps by (assumption || lia). cbn [bind].
      destruct (PageAlg.liveb _ _ _ _ _), (PageAlg.overlapsb _ _ _); reflexivity. }
    unfold kept. cbn [filter]. fold (kept pi t rev fac start stop l). revert Step.
    destruct (_ && _); intro Step.
    + destruct (push_returns out (piece a) ltac:(lia)) as (out1 & P & C).
      destruct (IH out1) as (v & V & R); [rewrite (vlen_push _ _ _ C); lia|].
      exists v. split; [rewrite V, C, <- app_assoc; reflexivity|].
      intros [|k] K; [inversion K|]. rewrite Step, P by exact K. apply R. cbn [length] in K. lia.
    + destruct (IH out) as (v & V & R); [lia|]. exists v. split; [exact V|].
      intros [|k] K; [inversion K|]. rewrite Step by exact K. apply R. cbn [length] in K. lia.
Qed.

(*** The addresses *)

Lemma less x y : page_less x y = Ok (digest_num x <? digest_num y).
Proof.
  destruct (R5_cmp_holds x y) as (o & R & O).
  change (page_less x y) with
    (o <- idris_core_Digest_Insts_CoreCmpOrd_cmp x y;
     match o with
     | Core_cmp_Ordering_Less => Ok true
     | Core_cmp_Ordering_Equal => Ok false
     | Core_cmp_Ordering_Greater => Ok false
     end).
  rewrite R. cbn [bind]. unfold Nat.ltb.
  destruct o; cbn [absOrdering] in O; symmetry in O; f_equal; symmetry.
  - apply Nat.leb_le. apply Nat.compare_lt_iff in O. exact O.
  - apply Nat.leb_gt. apply Nat.compare_eq_iff in O. lia.
  - apply Nat.leb_gt. apply Nat.compare_gt_iff in O. lia.
Qed.

(* The addresses among which next_address takes the least: those above last, or all. *)
Definition after (last : option idris_core_AnchorId_t) (x : idris_core_AnchorId_t) : Prop :=
  match last with None => True | Some y => digest_num y < digest_num x end.

(* The least of the addresses of l after last. *)
Definition least_after (last : option idris_core_AnchorId_t) (l : list idris_core_AnchorId_t)
  (r : option idris_core_AnchorId_t) : Prop :=
  match r with
  | None => forall x, In x l -> ~ after last x
  | Some a => In a l /\ after last a /\
      forall x, In x l -> after last x -> digest_num a <= digest_num x
  end.

Lemma next_address (pieces : alloc_vec_Vec page_Piece_t) last : exists r,
  least_after last (map page_Piece_aid (alloc_vec_Vec_to_list pieces)) r /\
  forall k, S (vlen pieces) <= k ->
    page_next_address k (alloc_vec_Vec_deref pieces) last = Ok r.
Proof.
  (* The invariant: best is the least of the addresses seen. *)
  assert (Loop : forall l seen best, least_after last seen best -> exists r,
    least_after last (seen ++ map page_Piece_aid l) r /\
    forall k, S (length l) <= k -> page_next_address_loop k l last best = Ok r).
  { induction l as [|a l IH]; intros seen best Best.
    - exists best. split; [rewrite app_nil_r; exact Best|].
      intros [|k] K; [inversion K|reflexivity].
    - set (x := a.(page_Piece_aid)).
      set (is_after := match last with None => true | Some y => digest_num y <? digest_num x end).
      set (better := match best with None => true | Some b => digest_num x <? digest_num b end).
      assert (After : is_after = true <-> after last x).
      { subst is_after. destruct last as [y|]; cbn [after]; [apply Nat.ltb_lt|tauto]. }
      assert (Step : forall k, page_next_address_loop (S k) (a :: l) last best =
        page_next_address_loop k l last (if is_after && better then Some x else best)).
      { intro k. cbn [page_next_address_loop
          core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next bind].
        fold x. subst is_after better.
        destruct last as [y|], best as [b|]; rewrite ?less; cbn [bind]; fold x;
          rewrite ?less; cbn [bind];
          repeat match goal with |- context [if ?c <? ?d then _ else _] =>
            destruct (c <? d) end; reflexivity. }
      destruct (IH (seen ++ [x]) (if is_after && better then Some x else best)) as (r & L & R).
      { destruct is_after eqn:A; cbn [andb].
        - pose proof (proj1 After eq_refl) as Ax.
          destruct best as [b|]; cbn [least_after] in Best; subst better.
          + destruct Best as (I & Ab & Least).
            destruct (Nat.ltb_spec (digest_num x) (digest_num b)) as [Lt|Ge]; cbn [least_after].
            * split; [apply in_app_iff; right; left; reflexivity|]. split; [exact Ax|].
              intros z Z Az. apply in_app_iff in Z. destruct Z as [Z|[<-|[]]]; [|lia].
              specialize (Least z Z Az). lia.
            * split; [apply in_app_iff; left; exact I|]. split; [exact Ab|].
              intros z Z Az. apply in_app_iff in Z. destruct Z as [Z|[<-|[]]]; [auto|exact Ge].
          + cbn [least_after]. split; [apply in_app_iff; right; left; reflexivity|].
            split; [exact Ax|]. intros z Z Az. apply in_app_iff in Z.
            destruct Z as [Z|[<-|[]]]; [destruct (Best z Z Az)|lia].
        - assert (N : ~ after last x) by (intro H; apply After in H; discriminate H).
          destruct best as [b|]; cbn [least_after] in *.
          + destruct Best as (I & Ab & Least). split; [apply in_app_iff; left; exact I|].
            split; [exact Ab|]. intros z Z Az. apply in_app_iff in Z.
            destruct Z as [Z|[<-|[]]]; [auto|destruct (N Az)].
          + intros z Z. apply in_app_iff in Z. destruct Z as [Z|[<-|[]]]; auto. }
      exists r. split; [rewrite <- app_assoc in L; exact L|].
      intros [|k] K; [inversion K|]. rewrite Step. apply R. cbn [length] in K. lia. }
  destruct (Loop (alloc_vec_Vec_to_list pieces) [] None (fun x I => match I with end))
    as (r & L & R).
  exists r. split; [exact L|exact R].
Qed.

Lemma insert_uniq_length {A} (O : GenericSpec.StrictOrder A) x l :
  length (GenericAlg.insert_uniq O x l) <= S (length l).
Proof.
  induction l as [|y l IH]; [reflexivity|]. cbn [GenericAlg.insert_uniq].
  destruct (GenericSpec.order_cmp O x y); cbn [length] in *; lia.
Qed.

Lemma sort_uniq_length {A} (O : GenericSpec.StrictOrder A) l :
  length (GenericAlg.sort_uniq O l) <= length l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [GenericAlg.sort_uniq].
  pose proof (insert_uniq_length O x (GenericAlg.sort_uniq O l)). cbn [length]. lia.
Qed.

(* The model has one ascending list; Rust takes its elements one after another. *)
Lemma addresses (pieces : alloc_vec_Vec page_Piece_t) : exists v,
  map absDigest (alloc_vec_Vec_to_list v) =
    GenericAlg.sort_uniq (OrderInstances.IdOrder Types.AnchorTag)
      (map absDigest (map page_Piece_aid (alloc_vec_Vec_to_list pieces))) /\
  forall k, 2 + 2 * vlen pieces <= k -> page_addresses k (alloc_vec_Vec_deref pieces) = Ok v.
Proof.
  set (ids := map page_Piece_aid (alloc_vec_Vec_to_list pieces)).
  set (O := OrderInstances.IdOrder Types.AnchorTag).
  (* The invariant: rest, what is left of the list, has the addresses after last. *)
  assert (Loop : forall rest out last,
    GenericRefl.Strong (GenericSpec.order_lt O) rest ->
    (forall z, In z rest <-> exists x, absDigest x = z /\ In x ids /\ after last x) ->
    (Z.of_nat (vlen out + length rest) <= usize_max)%Z ->
    exists v, map absDigest (alloc_vec_Vec_to_list v) =
        map absDigest (alloc_vec_Vec_to_list out) ++ rest /\
      forall k, 2 + vlen pieces + length rest <= k ->
        page_addresses_loop k last (alloc_vec_Vec_deref pieces) out = Ok v).
  { induction rest as [|z rest IH]; intros out last Sorted Rest Fits;
      destruct (next_address pieces last) as (r & Least & Next); fold ids in Least;
      (assert (Step : forall k, 1 + vlen pieces <= k ->
        page_addresses_loop (S k) last (alloc_vec_Vec_deref pieces) out =
        match r with
        | None => Ok out
        | Some a => out1 <- alloc_vec_Vec_push out a;
            page_addresses_loop k r (alloc_vec_Vec_deref pieces) out1
        end) by (intros k K; cbn [page_addresses_loop]; rewrite Next by exact K; reflexivity)).
    - destruct r as [a|].
      + destruct Least as (I & A & _). destruct (proj2 (Rest (absDigest a))). exists a. auto.
      + exists out. split; [symmetry; apply app_nil_r|].
        intros [|k] K; [inversion K|]. apply Step. cbn [length] in K. lia.
    - inversion Sorted as [|? ? Above Sorted']; subst. rewrite Forall_forall in Above.
      destruct (proj1 (Rest z) (or_introl eq_refl)) as (x & <- & I & A).
      destruct r as [a|]; [|destruct (Least x I A)].
      destruct Least as (Ia & Aa & Least). specialize (Least x I A).
      assert (E : a = x).
      { destruct (proj2 (Rest (absDigest a))) as [E|In']; [exists a; auto| |].
        - symmetry. exact (absDigest_inj _ _ E).
        - apply Above in In'. cbn in In'. lia. }
      subst a. cbn [length] in Fits.
      destruct (push_returns out x ltac:(lia)) as (out1 & P & C).
      destruct (IH out1 (Some x) Sorted') as (v & V & R).
      { intro z. split.
        - intro In'. destruct (proj1 (Rest z) (or_intror In')) as (y & <- & Iy & _).
          exists y. split; [reflexivity|]. split; [exact Iy|]. exact (Above _ In').
        - intros (y & <- & Iy & Ay). cbn [after] in Ay.
          destruct (proj2 (Rest (absDigest y))) as [E|In'];
            [|apply absDigest_inj in E; subst y; lia|exact In'].
          exists y. split; [reflexivity|]. split; [exact Iy|].
          destruct last as [l|]; cbn [after] in *; [lia|constructor]. }
      { rewrite (vlen_push _ _ _ C). lia. }
      exists v. split; [rewrite V, C, map_app, <- app_assoc; reflexivity|].
      intros [|k] K; [inversion K|]. cbn [length] in K. rewrite Step, P by lia. apply R. lia. }
  destruct (Loop (GenericAlg.sort_uniq O (map absDigest ids))
    (alloc_vec_Vec_new idris_core_AnchorId_t) None) as (v & V & R).
  - apply GenericRefl.sort_uniq_strong.
  - intro z. rewrite GenericRefl.sort_uniq_in, in_map_iff. cbn [after].
    split; [intros (x & E & I); exists x; auto|intros (x & E & I & _); exists x; auto].
  - pose proof (sort_uniq_length O (map absDigest ids)) as L. unfold ids in L at 2.
    rewrite !length_map in L. pose proof (vec_fits pieces) as F. unfold fits_usize in F.
    apply Z.leb_le in F. change (vlen (alloc_vec_Vec_new idris_core_AnchorId_t)) with 0. lia.
  - exists v. split; [exact V|]. intros k K. apply R.
    pose proof (sort_uniq_length O (map absDigest ids)) as L. unfold ids in L at 2.
    rewrite !length_map in L. unfold vlen in *. lia.
Qed.

(*** The pages *)

(* What Rust adds to the pages after last: a page different from the one before it. *)
Fixpoint fresh (last : option Types.PageIdx) (gs : list Types.PageIdx) : list Types.PageIdx :=
  match gs with
  | [] => []
  | g :: gs =>
      if match last with None => false | Some x => ManifestAlg.id_eqb x g end
      then fresh last gs else g :: fresh (Some g) gs
  end.

(* The model drops a page equal to the next one, Rust one equal to the previous. *)
Lemma compress_fresh gs : PageSpec.compress_pages gs = fresh None gs.
Proof.
  destruct gs as [|g gs]; [reflexivity|]. cbn [fresh]. revert g.
  induction gs as [|h gs IH]; intro g; [reflexivity|].
  change (PageSpec.compress_pages (g :: h :: gs)) with
    (if ManifestAlg.id_eqb g h then PageSpec.compress_pages (h :: gs)
     else g :: PageSpec.compress_pages (h :: gs)).
  rewrite IH. cbn [fresh]. destruct (ManifestAlg.id_eqb g h) eqn:E; [|reflexivity].
  apply ManifestRefl.id_eqb_spec in E. subst h. reflexivity.
Qed.

(* Like the goal S of W12, this needs usize to have 64 bits: one page for each position of the
   span is a possible length of a Vec. *)
Lemma u64_fits_usize (x : u64) : (Z.of_nat (num x) <= usize_max)%Z.
Proof. rewrite num_Z. exact (proj2 (to_Z_bounds x)). Qed.

Lemma pages (pieces : alloc_vec_Vec page_Piece_t) anchors (stop : u64) :
  (forall p : u64, exists g : option idris_core_PageIdx_t,
    option_map absNum g = PageAlg.choose_page anchors (num p) /\
    forall k, S (vlen pieces) <= k -> page_page_at k (alloc_vec_Vec_deref pieces) p = Ok g) ->
  forall n (p : u64) (out : alloc_vec_Vec idris_core_PageIdx_t) last,
  num p + n = num stop -> (Z.of_nat (vlen out + n) <= usize_max)%Z ->
  exists r, option_map (fun v => map absNum (alloc_vec_Vec_to_list v)) r =
      option_map (fun gs => map absNum (alloc_vec_Vec_to_list out) ++
        fresh (option_map absNum last) gs) (PageAlg.choose_pages anchors (num p) n) /\
    forall k, 2 + vlen pieces + n <= k ->
      page_pages_loop k (alloc_vec_Vec_deref pieces) stop out last p = Ok r.
Proof.
  intro At. induction n as [|n IH]; intros p out last Span Fits.
  - exists (Some out). split; [cbn; rewrite app_nil_r; reflexivity|].
    intros [|k] K; [inversion K|]. cbn [page_pages_loop].
    rewrite num_ltb, (proj2 (Nat.ltb_ge _ _)) by lia. reflexivity.
  - destruct (At p) as (g & G & R).
    pose proof (checked_add_num p 1%u64) as Next. change (num 1%u64) with 1 in Next.
    destruct (U64_checked_add p 1%u64) as [p'|] eqn:Sum; [|specialize (Next stop); lia].
    (* One iteration, g being the answer of page_at. *)
    assert (Step : forall k, S (vlen pieces) <= k ->
      page_pages_loop (S k) (alloc_vec_Vec_deref pieces) stop out last p =
      match g with
      | None => Ok None
      | Some x =>
          if match last with None => false | Some y => ManifestAlg.id_eqb (tag := Types.PageTag)
            (absNum y) (absNum x) end
          then page_pages_loop k (alloc_vec_Vec_deref pieces) stop out last p'
          else out1 <- alloc_vec_Vec_push (T := idris_core_PageIdx_t) out x;
            page_pages_loop k (alloc_vec_Vec_deref pieces) stop out1 (Some x) p'
      end).
    { intros k K. cbn [page_pages_loop].
      rewrite num_ltb, (proj2 (Nat.ltb_lt _ _)), R, Sum by lia.
      destruct g as [x|]; [|reflexivity]. destruct last as [y|]; cbn [bind
        core_option_Option_Insts_CoreOpsTry_traitTry_branch];
        [change (idris_core_PageIdx_Insts_CoreCmpPartialEqPageIdx_eq y x) with
          (Ok (scalar_eqb y x)); rewrite num_eqb; cbn [bind];
          unfold ManifestAlg.id_eqb, absNum; cbn [Types.id_nat]; destruct (_ =? _);
          [reflexivity|]|];
        destruct (alloc_vec_Vec_push (T := idris_core_PageIdx_t) out x); reflexivity. }
    cbn [PageAlg.choose_pages]. rewrite <- G. destruct g as [x|]; cbn [option_map].
    + replace (S (num p)) with (num p') by lia.
      revert Step. destruct (match last with None => false | Some y => _ end) eqn:Repeated;
        intro Step.
      * destruct (IH p' out last ltac:(lia) ltac:(lia)) as (r & V & Rr). exists r. split.
        -- rewrite V. destruct (PageAlg.choose_pages _ _ _) as [gs|]; [|reflexivity].
           cbn [option_map fresh]. destruct last as [y|]; [|discriminate Repeated].
           cbn [option_map]. rewrite Repeated. reflexivity.
        -- intros [|k] K; [inversion K|]. rewrite Step by lia. apply Rr. lia.
      * destruct (push_returns out x ltac:(lia)) as (out1 & P & C).
        destruct (IH p' out1 (Some x) ltac:(lia)) as (r & V & Rr);
          [rewrite (vlen_push _ _ _ C); lia|]. exists r. split.
        -- rewrite V, C, map_app. destruct (PageAlg.choose_pages _ _ _) as [gs|]; [|reflexivity].
           cbn [option_map fresh map]. rewrite <- app_assoc.
           destruct last as [y|]; cbn [option_map]; [rewrite Repeated|]; reflexivity.
        -- intros [|k] K; [inversion K|]. rewrite Step, P by lia. apply Rr. lia.
    + exists None. split; [reflexivity|]. intros [|k] K; [inversion K|]. apply Step. lia.
Qed.

(*** Pag1 and Pag2. cover *)

Theorem Pag_holds : Pag1 /\ Pag2.
Proof.
  assert (Live : forall pi t rev fac k a, S (vlen pi.(policy_Policy_rva)) <= k ->
    page_live k a pi t rev fac =
      Ok (PageAlg.liveb (absP pi) (num t) (absDigest rev) (absDigest fac) (absA a))).
  { intros pi t rev fac k a K. destruct Pol1_holds as (_ & _ & _ & RevA).
    unfold page_live. cbv zeta. rewrite RevA by exact K.
    change (idris_core_RevId_Insts_CoreCmpPartialEqRevId_eq a.(manifest_Anchor_rev) rev) with
      (idris_core_Digest_Insts_CoreCmpPartialEqDigest_eq a.(manifest_Anchor_rev) rev).
    change (idris_core_FacId_Insts_CoreCmpPartialEqFacId_eq a.(manifest_Anchor_fac) fac) with
      (idris_core_Digest_Insts_CoreCmpPartialEqDigest_eq a.(manifest_Anchor_fac) fac).
    rewrite (eq_digest (tag := Types.RevTag)), (eq_digest (tag := Types.FacTag)).
    unfold PageAlg.liveb, PageAlg.verifiedb, PolicyAlg.revAb.
    cbn [absA absP Types.ast Types.aid Types.arev Types.fac PolicyTypes.rva].
    destruct a.(manifest_Anchor_st); cbn [absStatus bind andb]; [|reflexivity|reflexivity].
    change (slice_to_list (alloc_vec_Vec_deref pi.(policy_Policy_rva))) with
      (alloc_vec_Vec_to_list pi.(policy_Policy_rva)).
    destruct (PolicyAlg.revokedb _ _ _); [reflexivity|]. cbn [negb andb].
    destruct (ManifestAlg.id_eqb _ _); reflexivity. }
  (* page is the page of the pieces seen so far; the model compares the rest with the first. *)
  assert (At : forall p l page, exists r,
    option_map absNum r =
      match page with
      | None => PageAlg.choose_page (map absA l) (num p)
      | Some g => if forallb (ManifestAlg.id_eqb (absNum g)) (PageAlg.pages_at (map absA l) (num p))
          then Some (absNum g) else None
      end /\
    forall k, S (length l) <= k -> page_page_at_loop k (map piece l) p page = Ok r).
  { intro p. induction l as [|a l IH]; intro page.
    - exists page. split; [destruct page; reflexivity|].
      intros [|k] K; [inversion K|reflexivity].
    - assert (Step : forall k, page_page_at_loop (S k) (map piece (a :: l)) p page =
        if PageAlg.spanb (num a.(manifest_Anchor_off)) (num a.(manifest_Anchor_len)) (num p)
        then match page with
          | None => page_page_at_loop k (map piece l) p (Some a.(manifest_Anchor_page))
          | Some g =>
              if ManifestAlg.id_eqb (tag := Types.PageTag) (absNum g)
                (absNum a.(manifest_Anchor_page))
              then page_page_at_loop k (map piece l) p page else Ok None
          end
        else page_page_at_loop k (map piece l) p page).
      { intro k. cbn [page_page_at_loop map
          core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next bind].
        cbn [piece page_Piece_off page_Piece_len page_Piece_page]. rewrite contains. cbn [bind].
        destruct (PageAlg.spanb _ _ _); [|reflexivity]. destruct page as [g|]; [|reflexivity].
        change (idris_core_PageIdx_Insts_CoreCmpPartialEqPageIdx_eq g a.(manifest_Anchor_page))
          with (Ok (scalar_eqb g a.(manifest_Anchor_page))).
        rewrite num_eqb. reflexivity. }
      assert (Next : forall page' r, (forall k, S (length l) <= k ->
        page_page_at_loop k (map piece l) p page' = Ok r) ->
        forall k, S (length (a :: l)) <= S k -> page_page_at_loop k (map piece l) p page' = Ok r)
        by (intros page' r R k K; apply R; cbn [length] in K; lia).
      unfold PageAlg.choose_page, PageAlg.pages_at. cbn [map filter].
      cbn [absA Types.aoff Types.alen]. revert Step.
      destruct (PageAlg.spanb _ _ _); intro Step; cbn [map forallb].
      + destruct page as [g|].
        * change (Types.page (absA a)) with (@absNum Types.PageTag a.(manifest_Anchor_page)).
          revert Step. destruct (ManifestAlg.id_eqb _ _); intro Step; cbn [andb].
          -- destruct (IH (Some g)) as (r & V & R). exists r. split; [exact V|].
             intros [|k] K; [inversion K|]. rewrite Step. exact (Next _ _ R k K).
          -- exists None. split; [reflexivity|]. intros [|k] K; [inversion K|]. apply Step.
        * destruct (IH (Some a.(manifest_Anchor_page))) as (r & V & R).
          exists r. split; [exact V|].
          intros [|k] K; [inversion K|]. rewrite Step. exact (Next _ _ R k K).
      + destruct (IH page) as (r & V & R). exists r. split; [exact V|].
        intros [|k] K; [inversion K|]. rewrite Step. exact (Next _ _ R k K). }
  assert (Cover : forall m pi t rev fac (start stop : u64), num start < num stop -> exists c,
    option_map (fun v => map absNum (alloc_vec_Vec_to_list v)) c.(page_Cover_pages) =
      option_map fst (PageAlg.cover (absM m) (absP pi) (num t) (absDigest rev) (absDigest fac)
        (num start) (num stop - num start)) /\
    map absDigest (alloc_vec_Vec_to_list c.(page_Cover_used)) =
      PageAlg.used (absM m) (absP pi) (num t) (absDigest rev) (absDigest fac)
        (num start) (num stop - num start) /\
    forall k, 2 + cover_size m pi start stop <= k ->
      page_cover k m pi t rev fac start stop = Ok c).
  { intros m pi t rev fac start stop Span.
    set (anchors := alloc_vec_Vec_to_list m.(manifest_Manifest_anchors)).
    set (l := kept pi t rev fac start stop anchors).
    destruct (cover_pieces pi t rev fac start stop Span (Live pi t rev fac) anchors
      (alloc_vec_Vec_new page_Piece_t)) as (pieces & V & R).
    { pose proof (vec_fits m.(manifest_Manifest_anchors)) as F. unfold fits_usize in F.
      apply Z.leb_le in F. exact F. }
    change (alloc_vec_Vec_to_list pieces = map piece l) in V.
    assert (L : vlen pieces <= length anchors)
      by (unfold vlen; rewrite V, length_map; apply kept_length).
    destruct (pages pieces (map absA l) stop) with (n := num stop - num start) (p := start)
      (out := alloc_vec_Vec_new idris_core_PageIdx_t) (last := @None idris_core_PageIdx_t)
      as (ps & P & Rp).
    { intro p. destruct (At p l None) as (g & G & Rg). exists g. split; [exact G|].
      intros k K. unfold vlen in K. rewrite V, length_map in K.
      change (page_page_at_loop k (alloc_vec_Vec_to_list pieces) p None = Ok g).
      rewrite V. exact (Rg k K). }
    { lia. }
    { pose proof (u64_fits_usize stop). change (vlen (alloc_vec_Vec_new idris_core_PageIdx_t))
        with 0. lia. }
    destruct (addresses pieces) as (used & U & Ru).
    exists {| page_Cover_pages := ps; page_Cover_used := used |}.
    cbn [page_Cover_pages page_Cover_used]. unfold PageAlg.cover, PageAlg.used.
    rewrite kept_intersecting. fold anchors l. split; [|split].
    - rewrite P. destruct (PageAlg.choose_pages _ _ _) as [gs|]; [|reflexivity].
      cbn [option_map fst]. rewrite compress_fresh. reflexivity.
    - refine (eq_trans U _). rewrite V, !map_map. reflexivity.
    - intros k K. unfold cover_size in K. fold (vlen m.(manifest_Manifest_anchors)) in L.
      change (page_cover k m pi t rev fac start stop) with
        (pieces <- page_cover_loop k anchors pi t rev fac start stop
           (alloc_vec_Vec_new page_Piece_t);
         o <- page_pages k (alloc_vec_Vec_deref pieces) start stop;
         v <- page_addresses k (alloc_vec_Vec_deref pieces);
         Ok {| page_Cover_pages := o; page_Cover_used := v |}).
      assert (E : length anchors = vlen m.(manifest_Manifest_anchors)) by reflexivity.
      rewrite R by lia. cbn [bind].
      change (page_pages k (alloc_vec_Vec_deref pieces) start stop) with
        (page_pages_loop k (alloc_vec_Vec_deref pieces) stop
          (alloc_vec_Vec_new idris_core_PageIdx_t) None start).
      rewrite Rp by lia. cbn [bind]. rewrite Ru by lia. reflexivity. }
  split; intros m pi t rev fac start stop Span;
    destruct (Cover m pi t rev fac start stop Span) as (c & P & U & R); exists c; auto.
Qed.

(* Hence an answer of cover with any bound k is the answer of the model. *)

Lemma extends_live k k' a pi t rev fac : k <= k' ->
  extends (page_live k a pi t rev fac) (page_live k' a pi t rev fac).
Proof. intro K. unfold page_live. extends_body. Qed.

Lemma extends_next_address pieces last k k' : k <= k' ->
  extends (page_next_address k pieces last) (page_next_address k' pieces last).
Proof.
  change (k <= k' -> extends (page_next_address_loop k (slice_to_list pieces) last None)
    (page_next_address_loop k' (slice_to_list pieces) last None)).
  generalize (slice_to_list pieces) as l. generalize (@None idris_core_AnchorId_t) as best.
  revert k'. induction k as [|k IH]; intros [|k'] best l K; try lia;
    cbn [page_next_address_loop]; extends_body.
Qed.

Lemma extends_page_at pieces p k k' : k <= k' ->
  extends (page_page_at k pieces p) (page_page_at k' pieces p).
Proof.
  change (k <= k' -> extends (page_page_at_loop k (slice_to_list pieces) p None)
    (page_page_at_loop k' (slice_to_list pieces) p None)).
  generalize (slice_to_list pieces) as l. generalize (@None idris_core_PageIdx_t) as page.
  revert k'. induction k as [|k IH]; intros [|k'] page l K; try lia;
    cbn [page_page_at_loop]; extends_body.
Qed.

Global Hint Resolve extends_live extends_next_address extends_page_at : extends.

Lemma extends_addresses pieces k k' : k <= k' ->
  extends (page_addresses k pieces) (page_addresses k' pieces).
Proof.
  unfold page_addresses. generalize (alloc_vec_Vec_new idris_core_AnchorId_t) as out.
  generalize (@None idris_core_AnchorId_t) as last.
  revert k'. induction k as [|k IH]; intros [|k'] last out K; try lia;
    cbn [page_addresses_loop]; extends_body.
Qed.

Lemma extends_pages pieces start stop k k' : k <= k' ->
  extends (page_pages k pieces start stop) (page_pages k' pieces start stop).
Proof.
  unfold page_pages. generalize (alloc_vec_Vec_new idris_core_PageIdx_t) as out.
  generalize (@None idris_core_PageIdx_t) as last. generalize start as p.
  revert k'. induction k as [|k IH]; intros [|k'] p last out K; try lia;
    cbn [page_pages_loop]; extends_body.
Qed.

Lemma extends_cover_loop pi t rev fac start stop k k' l out : k <= k' ->
  extends (page_cover_loop k l pi t rev fac start stop out)
    (page_cover_loop k' l pi t rev fac start stop out).
Proof.
  revert k' l out. induction k as [|k IH]; intros [|k'] l out K; try lia;
    cbn [page_cover_loop]; extends_body.
Qed.

Global Hint Resolve extends_addresses extends_pages extends_cover_loop : extends.

Lemma extends_cover m pi t rev fac start stop k k' : k <= k' ->
  extends (page_cover k m pi t rev fac start stop) (page_cover k' m pi t rev fac start stop).
Proof. intro K. unfold page_cover. extends_body. Qed.

Global Hint Resolve extends_cover : extends.

Lemma cover_any_bound k m pi t rev fac (start stop : u64) c : num start < num stop ->
  page_cover k m pi t rev fac start stop = Ok c ->
  option_map (fun v => map absNum (alloc_vec_Vec_to_list v)) c.(page_Cover_pages) =
    option_map fst (PageAlg.cover (absM m) (absP pi) (num t) (absDigest rev) (absDigest fac)
      (num start) (num stop - num start)) /\
  map absDigest (alloc_vec_Vec_to_list c.(page_Cover_used)) =
    PageAlg.used (absM m) (absP pi) (num t) (absDigest rev) (absDigest fac)
      (num start) (num stop - num start).
Proof.
  intros Span H. destruct Pag_holds as [Pages Used].
  destruct (Pages m pi t rev fac start stop Span) as (c1 & P & R1).
  destruct (Used m pi t rev fac start stop Span) as (c2 & U & R2).
  apply (extends_cover m pi t rev fac start stop k (k + (2 + cover_size m pi start stop))
    ltac:(lia)) in H.
  rewrite R1 in H by lia. injection H as <-.
  specialize (R1 _ (le_n _)). rewrite R2 in R1 by lia. injection R1 as <-. auto.
Qed.

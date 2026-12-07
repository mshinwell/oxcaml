(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)


(* Proofs of the statements of FlambdaRefinesModuloRenamingFixingSpec.v.
   Nothing here needs review.

   The comparison is an equivalence by the identity, the inverse and the
   composite of permutations, each of which fixes what the permutations
   that it is made of fix. For two expressions, a source that exits from
   a start is run again from the start with one cell more, a mark: a
   block of a tag that no other cell has, which holds every location of
   the start. By FlambdaHeapExtendsRunProofs.cells_more_exactly the two
   runs with the mark are the runs without it, moved, with the mark as
   it was. The permutation that relates the two exits with the mark
   must send the mark to itself, so it fixes the locations of the start;
   composed with the permutations of the two runs, it relates the exits
   without the mark. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaHeapSpec
  FlambdaHeapLawsProofs FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaLocationsSpec FlambdaLocationsProofs FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaExitWorldProofs
  FlambdaHeapExtendsSpec FlambdaHeapExtendsProofs FlambdaUpToLocationsProofs
  FlambdaUpToLocationsMachineProofs FlambdaRefinesModuloRenamingSpec
  FlambdaRefinesModuloRenamingProofs FlambdaRefinesModuloSpec
  FlambdaHeapExtendsRunSpec FlambdaHeapExtendsRunProofs
  FlambdaRefinesModuloRenamingFixingSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison                                                           *)
(* ======================================================================== *)

Theorem exits_modulo_renaming_fixing_nil :
  exits_modulo_renaming_fixing_nil_statement.
Proof.
  intros vs hp vs' hp'. split.
  - intros (p & _ & Hvalues & Hcells). exists p.
    split; [ exact Hvalues | exact Hcells ].
  - intros (p & Hvalues & Hcells). exists p.
    split; [ intros l Hl; discriminate Hl | ].
    split; [ exact Hvalues | exact Hcells ].
Qed.

Theorem exits_modulo_renaming_fixing_equivalence :
  exits_modulo_renaming_fixing_equivalence_statement.
Proof.
  intros ls. split; [ | split ].
  - intros vs hp. exists identity_permutation.
    split; [ intros l _; reflexivity | ]. split.
    + symmetry. apply permute_values_identity.
    + intros l. change (permute identity_permutation l) with l.
      symmetry. apply option_map_cell_identity.
  - intros vs hp vs' hp' (p & Hfixes & -> & Hcells).
    exists (inverse_permutation p). split.
    + intros l Hl. rewrite <- (Hfixes l Hl) at 1. apply permute_inverse_l.
    + split; [ symmetry; apply permute_values_inverse | ].
      intros l'. pose proof (Hcells (permute (inverse_permutation p) l'))
        as Hcell.
      rewrite permute_inverse_r in Hcell. rewrite Hcell. symmetry.
      apply option_map_cell_inverse.
  - intros vs1 hp1 vs2 hp2 vs3 hp3 (p1 & Hfixes1 & -> & Hcells1)
      (p2 & Hfixes2 & -> & Hcells2).
    exists (compose_permutation p2 p1). split.
    + intros l Hl. rewrite permute_compose, (Hfixes1 l Hl).
      exact (Hfixes2 l Hl).
    + split; [ symmetry; apply permute_values_compose | ].
      intros l. rewrite permute_compose, option_map_cell_compose.
      rewrite (Hcells2 (permute p1 l)), (Hcells1 l). reflexivity.
Qed.

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

Theorem refines_modulo_renaming_of_fixing :
  refines_modulo_renaming_of_fixing_statement.
Proof.
  intros ls source target Hrefines.
  apply
    (refines_world_weaken
       (worlds_modulo (exits_modulo_renaming_fixing ls)));
    [ | exact Hrefines ].
  intros w w' (Hcont & p & _ & Hvalues & Hcells). split; [ exact Hcont | ].
  exists p. split; [ exact Hvalues | exact Hcells ].
Qed.

(* Two empty blocks of tags 0 and 1, and two heaps that bind locations 1
   and 2 to them, in the two orders. *)
Definition block_of_tag_0 : cell := Cell_block Cell_mutable 0%Z [].

Definition block_of_tag_1 : cell := Cell_block Cell_mutable 1%Z [].

Definition heap_in_order : heap :=
  [(1%positive, block_of_tag_0); (2%positive, block_of_tag_1)].

Definition heap_exchanged : heap :=
  [(1%positive, block_of_tag_1); (2%positive, block_of_tag_0)].

(* The state that applies an unbound continuation to no argument, on a
   heap. *)
Definition exit_on (h : heap) : state :=
  State (exit_with []) [] [] empty_static_env h no_reads.

Theorem refines_modulo_renaming_fixing_stronger :
  refines_modulo_renaming_fixing_stronger_statement.
Proof.
  assert (Hsource :
    behaves (exit_on heap_in_order) (Exits 1%positive [] heap_in_order)).
  { exists 1%nat, no_reads. vm_compute. reflexivity. }
  assert (Htarget :
    behaves (exit_on heap_exchanged) (Exits 1%positive [] heap_exchanged)).
  { exists 1%nat, no_reads. vm_compute. reflexivity. }
  exists (exit_on heap_in_order), (exit_on heap_exchanged).
  split; [ | split; [ | split ] ].
  - intros l Hl. vm_compute in Hl.
    destruct Hl as [<- | [<- | []]]; vm_compute; reflexivity.
  - intros l Hl. vm_compute in Hl.
    destruct Hl as [<- | [<- | []]]; vm_compute; reflexivity.
  - apply (equivalent_modulo_renaming_refines_one _ _).
    apply (exits_equivalent_modulo_renaming _ _ _ _ _ _ _ Hsource Htarget).
    (* The exchange of the two locations. *)
    exists [(1%positive, 2%positive)]. split; [ reflexivity | ].
    intros l. cbn [permute]. unfold swap.
    destruct (Pos.eqb_spec l 1) as [-> | Hl1]; [ reflexivity | ].
    destruct (Pos.eqb_spec l 2) as [-> | Hl2]; [ reflexivity | ].
    unfold heap_in_order, heap_exchanged.
    rewrite !lookup_other by assumption. reflexivity.
  - (* A permutation that fixes location 1 finds the block of tag 1
       there in the second heap, and that of tag 0 in the first. *)
    intros [Hexits _].
    apply exits_world_behaves in Hsource.
    destruct Hsource as (statics & rd & Hw).
    destruct (Hexits _ Hw) as (w' & Hw' & _ & p & Hfixes & _ & Hcells).
    destruct (exits_world_of_behaves _ _ _ _ _ Htarget Hw')
      as (_ & _ & Hheap).
    assert (Hp1 : permute p 1%positive = 1%positive).
    { apply Hfixes. vm_compute. reflexivity. }
    specialize (Hcells 1%positive). rewrite Hp1, Hheap in Hcells.
    vm_compute in Hcells. discriminate Hcells.
Qed.

(* ======================================================================== *)
(* The mark                                                                 *)
(* ======================================================================== *)

(* The tag of a block; an array counts as tag 0. A permutation does not
   change it. *)
Definition block_tag (c : cell) : Z :=
  match c with
  | Cell_block _ tag _ => tag
  | Cell_array _ _ => 0%Z
  end.

Lemma block_tag_permute (p : permutation) (c : cell) :
  block_tag (permute_cell p c) = block_tag c.
Proof. destruct c; reflexivity. Qed.

(* A tag greater than that of every entry of a heap. *)
Definition fresh_tag (h : heap) : Z :=
  Z.succ (fold_right (fun b acc => Z.max (block_tag (snd b)) acc) 0%Z h).

(* Every cell that a lookup finds in the heap has a tag below [t]. *)
Definition tags_below (h : heap) (t : Z) : Prop :=
  ∀ (x : location) (c : cell), lookup x h = Some c -> (block_tag c < t)%Z.

Lemma fresh_tag_above (h : heap) (x : location) (c : cell) :
  (x, c) ∈ h -> (block_tag c < fresh_tag h)%Z.
Proof.
  induction h as [ | [y d] h IH]; [ intros [] | ].
  intros [Heq | Hin]; unfold fresh_tag in *; cbn [fold_right snd].
  - injection Heq as -> ->. lia.
  - specialize (IH Hin). lia.
Qed.

Lemma tags_below_fresh_l (h1 h2 : heap) :
  tags_below h1 (fresh_tag (h1 ++ h2)).
Proof.
  intros x c Hc. apply (fresh_tag_above _ x). apply in_or_app. left.
  exact (lookup_in _ _ _ Hc).
Qed.

Lemma tags_below_fresh_r (h1 h2 : heap) :
  tags_below h2 (fresh_tag (h1 ++ h2)).
Proof.
  intros x c Hc. apply (fresh_tag_above _ x). apply in_or_app. right.
  exact (lookup_in _ _ _ Hc).
Qed.

Lemma tags_below_permute (q : permutation) (h : heap) (t : Z) :
  tags_below h t -> tags_below (permute_heap q h) t.
Proof.
  intros Hbelow y c Hy. rewrite <- (permute_inverse_r q y) in Hy.
  rewrite lookup_permute_heap in Hy.
  destruct (lookup (permute (inverse_permutation q) y) h) as [c0 | ] eqn:Hc0;
    [ | discriminate Hy ].
  injection Hy as <-. rewrite block_tag_permute. exact (Hbelow _ _ Hc0).
Qed.

Lemma is_bound_of_lookup (h : heap) (l : location) (c : cell) :
  lookup l h = Some c -> is_bound l h = true.
Proof. intros Hl. unfold is_bound. rewrite Hl. reflexivity. Qed.

(* The mark: a mutable block of the tag given, whose fields are the
   locations of the list, in order. *)
Definition mark_cell (tag : Z) (ls : list location) : cell :=
  Cell_block Cell_mutable tag (map Value_location ls).

(* The heap with the mark at its fresh location. *)
Definition marked_heap (tag : Z) (ls : list location) (hp : heap) : heap :=
  (FlambdaHeapSpec.fresh_location hp, mark_cell tag ls) :: hp.

(* A permutation that leaves the mark as it is fixes each location of
   the list. *)
Lemma mark_fixed (p : permutation) (tag : Z) (ls : list location) :
  permute_cell p (mark_cell tag ls) = mark_cell tag ls ->
  ∀ l : location, l ∈ ls -> permute p l = l.
Proof.
  unfold mark_cell. cbn [permute_cell]. intros Heq.
  injection Heq as Heq. induction ls as [ | a ls IH]; [ intros l [] | ].
  cbn [map] in Heq. injection Heq as Ha Hrest.
  intros l [<- | Hl]; [ exact Ha | exact (IH Hrest l Hl) ].
Qed.

Lemma locations_of_mark (tag : Z) (ls : list location) (l : location) :
  l ∈ locations_of_cell (mark_cell tag ls) -> l ∈ ls.
Proof.
  unfold locations_of_cell, mark_cell. cbn [values_of_cell].
  rewrite in_flat_map. intros (v & Hv & Hl).
  apply in_map_iff in Hv. destruct Hv as (l0 & <- & Hl0).
  cbn [locations_of_value] in Hl. destruct Hl as [<- | []]. exact Hl0.
Qed.

(* The mark is at a location that the heap does not bind. *)
Lemma mark_not_bound (hp : heap) :
  is_bound (FlambdaHeapSpec.fresh_location hp) hp = false.
Proof.
  unfold is_bound. rewrite FlambdaHeapLawsProofs.fresh_location.
  reflexivity.
Qed.

Lemma marked_heap_extends (tag : Z) (ls : list location) (hp : heap) :
  heap_extends hp (marked_heap tag ls hp).
Proof.
  apply heap_extends_fresh; [ apply heap_extends_refl | ].
  apply FlambdaHeapLawsProofs.fresh_location.
Qed.

(* With the mark of its own locations, a state whose heap binds every
   location that it holds still does. *)
Lemma marked_state_bound (e : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (tag : Z) :
  state_locations_bound (State e vars conts statics hp rd) ->
  state_locations_bound
    (State e vars conts statics
       (marked_heap tag
          (locations_of_state (State e vars conts statics hp rd)) hp)
       rd).
Proof.
  intros Hbound l Hl.
  set (ls := locations_of_state (State e vars conts statics hp rd)) in *.
  assert (Hmore :
    ∀ l0 : location, l0 ∈ ls -> is_bound l0 (marked_heap tag ls hp) = true).
  { intros l0 Hl0. unfold marked_heap, is_bound. cbn [lookup].
    destruct (Pos.eqb l0 (FlambdaHeapSpec.fresh_location hp));
      [ reflexivity | exact (Hbound l0 Hl0) ]. }
  cbn [state_heap]. unfold locations_of_state in Hl.
  cbn [state_vars state_conts state_statics state_heap state_reads] in Hl.
  change (locations_of_heap (marked_heap tag ls hp))
    with ((FlambdaHeapSpec.fresh_location hp
           :: locations_of_cell (mark_cell tag ls))
          ++ locations_of_heap hp) in Hl.
  rewrite !in_app_iff in Hl.
  destruct Hl as [Hl | [Hl | [Hl | [[[Hl | Hl] | Hl] | Hl]]]].
  - apply Hmore. unfold ls, locations_of_state. cbn [state_vars].
    rewrite !in_app_iff. tauto.
  - apply Hmore. unfold ls, locations_of_state. cbn [state_conts].
    rewrite !in_app_iff. tauto.
  - apply Hmore. unfold ls, locations_of_state. cbn [state_statics].
    rewrite !in_app_iff. tauto.
  - subst l. unfold marked_heap, is_bound. cbn [lookup].
    rewrite Pos.eqb_refl. reflexivity.
  - apply Hmore. exact (locations_of_mark tag ls l Hl).
  - apply Hmore. unfold ls, locations_of_state. cbn [state_heap].
    rewrite !in_app_iff. tauto.
  - apply Hmore. unfold ls, locations_of_state. cbn [state_reads].
    rewrite !in_app_iff. tauto.
Qed.

(* ======================================================================== *)
(* Two expressions                                                          *)
(* ======================================================================== *)

(* From a start whose heap binds every location that it holds, a
   refinement modulo a renaming of two expressions is one modulo a
   renaming that fixes the locations of the start. The source and the
   target are run again from the start with the mark of its locations,
   at a tag above every tag of the heap of the start and of the world
   that the source leaves. *)
Lemma refines_fixing_of_renaming (source target : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  expr_refines_modulo_renaming source target ->
  state_locations_bound (State source vars conts statics hp rd) ->
  refines_modulo_renaming_fixing
    (locations_of_state (State source vars conts statics hp rd))
    (State source vars conts statics hp rd)
    (State target vars conts statics hp rd).
Proof.
  intros Hrefines Hbound.
  split; [ | exact (proj2 (Hrefines vars conts statics hp rd Hbound)) ].
  intros w Hw.
  set (ls := locations_of_state (State source vars conts statics hp rd))
    in *.
  set (tag := fresh_tag (exit_heap w ++ hp)).
  set (m := FlambdaHeapSpec.fresh_location hp).
  set (hpm := marked_heap tag ls hp).
  (* What the heap with the mark binds. *)
  assert (Hmark : lookup m hpm = Some (mark_cell tag ls)).
  { unfold hpm, marked_heap, m. cbn [lookup]. rewrite Pos.eqb_refl.
    reflexivity. }
  assert (Hother : ∀ x : location, x <> m -> lookup x hpm = lookup x hp).
  { intros x Hx. unfold hpm, marked_heap. apply lookup_other. exact Hx. }
  assert (Hm_hp : is_bound m hp = false) by apply mark_not_bound.
  assert (Hm_hpm : is_bound m hpm = true)
    by exact (is_bound_of_lookup _ _ _ Hmark).
  assert (HboundM : state_locations_bound
                      (State source vars conts statics hpm rd))
    by exact (marked_state_bound source vars conts statics hp rd tag Hbound).
  assert (HextS :
    state_extends (State source vars conts statics hp rd)
      (State source vars conts statics hpm rd)).
  { repeat split. exact (marked_heap_extends tag ls hp). }
  assert (HextT :
    state_extends (State target vars conts statics hp rd)
      (State target vars conts statics hpm rd)).
  { repeat split. exact (marked_heap_extends tag ls hp). }
  (* The three runs: the source with the mark, the target with the mark,
     and the target. *)
  destruct (cells_more_exactly _ _ Hbound HextS)
    as (_ & _ & HforwardS & _).
  destruct (HforwardS w Hw) as (wp & Hwp & HtrS).
  destruct (Hrefines vars conts statics hpm rd HboundM) as [HexitsM _].
  destruct (HexitsM wp Hwp) as (wq & Hwq & Hcontq & p & Hvp & Hcp).
  destruct
    (cells_more_exactly (State target vars conts statics hp rd)
       (State target vars conts statics hpm rd) Hbound HextT)
    as (_ & _ & _ & HbackT).
  destruct (HbackT wq Hwq) as (w' & Hw' & HtrT).
  cbn [state_heap] in HtrS, HtrT.
  destruct HtrS as (HcontS & q & HvS & HknownS & HextS' & HoldS & HextraS).
  destruct HtrT as (HcontT & q' & HvT & HknownT & HextT' & HoldT & HextraT).
  assert (HtagsH : tags_below (permute_heap q (exit_heap w)) tag).
  { apply tags_below_permute. exact (tags_below_fresh_l (exit_heap w) hp). }
  assert (Htagshp : tags_below hp tag)
    by exact (tags_below_fresh_r (exit_heap w) hp).
  (* The mark is where it was in the target with the mark, and [p]
     sends the mark to itself: no other cell has its tag. *)
  assert (Hmq : lookup m (exit_heap wq) = Some (mark_cell tag ls)).
  { rewrite (HoldT m (HextraT m Hm_hpm Hm_hp)). exact Hmark. }
  assert (Hpm :
    permute p m = m
    ∧ permute_cell p (mark_cell tag ls) = mark_cell tag ls).
  { set (x := permute (inverse_permutation p) m).
    pose proof (Hcp x) as Hx. unfold x in Hx.
    rewrite permute_inverse_r, Hmq in Hx. fold x in Hx.
    destruct (lookup x (exit_heap wp)) as [c | ] eqn:Hc;
      [ | discriminate Hx ].
    injection Hx as Hpc.
    assert (Hctag : block_tag c = tag).
    { rewrite <- (block_tag_permute p c), <- Hpc. reflexivity. }
    destruct (is_bound x (permute_heap q (exit_heap w))) eqn:Hb.
    - exfalso. rewrite (HextS' x Hb) in Hc.
      pose proof (HtagsH _ _ Hc). lia.
    - rewrite (HoldS x Hb) in Hc.
      destruct (Pos.eq_dec x m) as [Hxm | Hxm].
      + rewrite Hxm, Hmark in Hc. injection Hc as <-.
        split; [ | symmetry; exact Hpc ].
        rewrite <- Hxm at 1. unfold x. apply permute_inverse_r.
      + exfalso. rewrite (Hother x Hxm) in Hc.
        pose proof (Htagshp _ _ Hc). lia. }
  destruct Hpm as [Hpm HpM].
  pose proof (mark_fixed p tag ls HpM) as HpL.
  (* Without the mark, [p] relates the two heaps moved. *)
  assert (Hmap :
    ∀ y : location,
      lookup (permute p y) (permute_heap q' (exit_heap w'))
      = option_map (permute_cell p)
          (lookup y (permute_heap q (exit_heap w)))).
  { intros y.
    destruct (lookup y (permute_heap q (exit_heap w))) as [c | ] eqn:Hy.
    - assert (Hyp : lookup y (exit_heap wp) = Some c).
      { rewrite (HextS' y (is_bound_of_lookup _ _ _ Hy)). exact Hy. }
      pose proof (Hcp y) as Hpy. rewrite Hyp in Hpy.
      cbn [option_map] in Hpy.
      destruct (is_bound (permute p y) (permute_heap q' (exit_heap w')))
        eqn:Hb.
      + rewrite <- (HextT' _ Hb). exact Hpy.
      + (* The location is neither the mark nor one of the start. *)
        exfalso. rewrite (HoldT _ Hb) in Hpy.
        destruct (Pos.eq_dec (permute p y) m) as [Hym | Hym].
        * rewrite Hym, Hmark in Hpy. injection Hpy as Hpc.
          assert (Hctag : block_tag c = tag).
          { rewrite <- (block_tag_permute p c), <- Hpc. reflexivity. }
          pose proof (HtagsH _ _ Hy). lia.
        * rewrite (Hother _ Hym) in Hpy.
          destruct (HknownT _ (is_bound_of_lookup _ _ _ Hpy))
            as [Hq'y Hboundy].
          rewrite <- Hq'y, is_bound_permute_heap, Hboundy in Hb.
          discriminate Hb.
    - destruct (lookup (permute p y) (permute_heap q' (exit_heap w')))
        as [c' | ] eqn:Hc'; [ exfalso | reflexivity ].
      assert (Hy' : is_bound y (permute_heap q (exit_heap w)) = false).
      { unfold is_bound. rewrite Hy. reflexivity. }
      pose proof (Hcp y) as Hpy.
      rewrite (HextT' _ (is_bound_of_lookup _ _ _ Hc')), Hc', (HoldS y Hy')
        in Hpy.
      destruct (Pos.eq_dec y m) as [Hym | Hym].
      + (* The mark is not bound by the heap of the target, moved. *)
        rewrite Hym, Hpm in Hc'.
        pose proof (is_bound_of_lookup _ _ _ Hc') as Hb.
        rewrite (HextraT m Hm_hpm Hm_hp) in Hb. discriminate Hb.
      + (* A location of the start is bound by the heap moved. *)
        rewrite (Hother _ Hym) in Hpy.
        destruct (lookup y hp) as [c0 | ] eqn:Hc0;
          [ | cbn [option_map] in Hpy; discriminate Hpy ].
        destruct (HknownS _ (is_bound_of_lookup _ _ _ Hc0))
          as [Hqy Hboundy].
        rewrite <- Hqy, is_bound_permute_heap, Hboundy in Hy'.
        discriminate Hy'. }
  exists w'. split; [ exact Hw' | ].
  unfold worlds_modulo, exits_modulo_renaming_fixing.
  split; [ rewrite <- HcontT, <- Hcontq, HcontS; reflexivity | ].
  exists (compose_permutation (inverse_permutation q')
            (compose_permutation p q)).
  split; [ | split ].
  - intros l Hl. apply among_In in Hl.
    assert (Hb : is_bound l hp = true) by exact (Hbound l Hl).
    rewrite !permute_compose, (proj1 (HknownS l Hb)), (HpL l Hl).
    rewrite <- (proj1 (HknownT l Hb)) at 1. apply permute_inverse_l.
  - rewrite <- (permute_values_inverse q' (exit_values w')), <- HvT, Hvp,
      HvS.
    rewrite !permute_values_compose. reflexivity.
  - intros l. pose proof (Hmap (permute q l)) as Hl.
    rewrite lookup_permute_heap in Hl.
    rewrite <- (permute_inverse_r q' (permute p (permute q l))) in Hl.
    rewrite lookup_permute_heap in Hl.
    rewrite !permute_compose, !option_map_cell_compose.
    rewrite <- Hl. symmetry. apply option_map_cell_inverse.
Qed.

Theorem expr_refines_modulo_renaming_fixing_iff :
  expr_refines_modulo_renaming_fixing_iff_statement.
Proof.
  intros source target. split.
  - intros Hrefines vars conts statics hp rd Hbound.
    exact
      (refines_fixing_of_renaming source target vars conts statics hp rd
         Hrefines Hbound).
  - intros Hrefines vars conts statics hp rd Hbound.
    apply (refines_modulo_renaming_of_fixing
             (locations_of_state (State source vars conts statics hp rd))).
    exact (Hrefines vars conts statics hp rd Hbound).
Qed.

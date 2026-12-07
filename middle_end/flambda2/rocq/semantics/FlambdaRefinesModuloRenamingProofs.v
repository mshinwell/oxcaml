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

(* Proofs of the statements of FlambdaRefinesModuloRenamingSpec.v.
   Nothing here needs review.

   The comparison is an equivalence by the identity, the inverse and the
   composite of permutations, as in FlambdaUpToLocationsProofs.v, and
   FlambdaExitWorldProofs.v carries its laws to the relations between
   states. A state and the state moved by a permutation go wrong
   together, diverge together and leave worlds that are the same modulo
   a renaming, by the statements of FlambdaLocationsMachineSpec.v and
   FlambdaExitWorldActionsSpec.v; the relations are then equivariant by
   their transitivity. A location is found in a heap when a lookup finds
   it, as a key or in the cell found; the laws of the heap as a finite
   map follow from that and from the lookup in a heap moved. The
   statements about definite terms are proved by running the terms. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaHeapSpec FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaLocationsSpec FlambdaLocationsProofs FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaExitWorldProofs
  FlambdaUpToLocationsSpec FlambdaUpToLocationsProofs
  FlambdaContainerTypesProofs
  FlambdaPrimitive FlambdaNominalProofs FlambdaLocationsMachineProofs
  FlambdaUpToLocationsMachineProofs FlambdaExitWorldActionsSpec
  FlambdaExitWorldActionsProofs.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2 Require Import FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison is an equivalence                                         *)
(* ======================================================================== *)

Theorem exits_modulo_renaming_refl : exits_modulo_renaming_refl_statement.
Proof.
  intros vs hp. exists identity_permutation. split.
  - symmetry. apply permute_values_identity.
  - intros l. change (permute identity_permutation l) with l.
    symmetry. apply option_map_cell_identity.
Qed.

Theorem exits_modulo_renaming_sym : exits_modulo_renaming_sym_statement.
Proof.
  intros vs hp vs' hp' (p & -> & Hcells). exists (inverse_permutation p).
  split.
  - symmetry. apply permute_values_inverse.
  - intros l'. pose proof (Hcells (permute (inverse_permutation p) l'))
      as Hcell.
    rewrite permute_inverse_r in Hcell. rewrite Hcell. symmetry.
    apply option_map_cell_inverse.
Qed.

Theorem exits_modulo_renaming_trans : exits_modulo_renaming_trans_statement.
Proof.
  intros vs1 hp1 vs2 hp2 vs3 hp3 (p1 & -> & Hcells1) (p2 & -> & Hcells2).
  exists (compose_permutation p2 p1). split.
  - symmetry. apply permute_values_compose.
  - intros l. rewrite permute_compose, option_map_cell_compose.
    rewrite (Hcells2 (permute p1 l)), (Hcells1 l). reflexivity.
Qed.

(* The same of two worlds: an equivalence. *)
Lemma worlds_modulo_renaming_refl (w : exit_world) :
  worlds_modulo_renaming w w.
Proof. split; [ reflexivity | apply exits_modulo_renaming_refl ]. Qed.

Lemma worlds_modulo_renaming_sym (w w' : exit_world) :
  worlds_modulo_renaming w w' -> worlds_modulo_renaming w' w.
Proof.
  intros (Hcont & Hexits). split; [ symmetry; exact Hcont | ].
  exact (exits_modulo_renaming_sym _ _ _ _ Hexits).
Qed.

Lemma worlds_modulo_renaming_trans (w w' w'' : exit_world) :
  worlds_modulo_renaming w w' ->
  worlds_modulo_renaming w' w'' ->
  worlds_modulo_renaming w w''.
Proof.
  intros (Hcont & Hexits) (Hcont' & Hexits'). split.
  - rewrite Hcont. exact Hcont'.
  - exact (exits_modulo_renaming_trans _ _ _ _ _ _ Hexits Hexits').
Qed.

(* ======================================================================== *)
(* Between [refines] and the relation up to locations                       *)
(* ======================================================================== *)

Theorem same_exit_modulo_renaming : same_exit_modulo_renaming_statement.
Proof.
  intros w w' (Hcont & Hvalues & Hheap). split; [ exact Hcont | ].
  rewrite <- Hvalues, <- Hheap. apply exits_modulo_renaming_refl.
Qed.

Theorem refines_modulo_renaming_of_refines :
  refines_modulo_renaming_of_refines_statement.
Proof.
  intros source target Hrefines.
  apply (refines_world_weaken same_exit).
  - exact same_exit_modulo_renaming.
  - apply refines_world_same, Hrefines.
Qed.

Theorem expr_refines_modulo_renaming_of_expr_refines :
  expr_refines_modulo_renaming_of_expr_refines_statement.
Proof.
  intros source target Hrefines vars conts statics hp rd _.
  apply refines_modulo_renaming_of_refines, Hrefines.
Qed.

Theorem worlds_up_to_locations_of_modulo_renaming :
  worlds_up_to_locations_of_modulo_renaming_statement.
Proof.
  intros w w' (Hcont & p & Hvalues & Hcells). split; [ exact Hcont | ].
  exists p. split; [ exact Hvalues | ]. intros l _. apply Hcells.
Qed.

Theorem refines_up_to_locations_of_modulo_renaming :
  refines_up_to_locations_of_modulo_renaming_statement.
Proof.
  intros source target Hrefines.
  apply (refines_world_weaken worlds_modulo_renaming).
  - exact worlds_up_to_locations_of_modulo_renaming.
  - exact Hrefines.
Qed.

Theorem expr_refines_up_to_locations_of_modulo_renaming :
  expr_refines_up_to_locations_of_modulo_renaming_statement.
Proof.
  intros source target Hrefines vars conts statics hp rd Hbound.
  apply refines_up_to_locations_of_modulo_renaming, Hrefines, Hbound.
Qed.

(* ======================================================================== *)
(* The relation is a preorder                                               *)
(* ======================================================================== *)

Theorem refines_modulo_renaming_refl : refines_modulo_renaming_refl_statement.
Proof.
  intros s. apply refines_modulo_renaming_of_refines, refines_refl.
Qed.

Theorem refines_modulo_renaming_trans :
  refines_modulo_renaming_trans_statement.
Proof.
  intros s1 s2 s3 H12 H23.
  apply (refines_world_weaken
           (fun w w'' =>
              ∃ w' : exit_world,
                worlds_modulo_renaming w w' ∧ worlds_modulo_renaming w' w'')).
  - intros w w'' (w' & H & H').
    exact (worlds_modulo_renaming_trans w w' w'' H H').
  - exact (refines_world_trans _ _ _ _ _ H12 H23).
Qed.

Theorem expr_refines_modulo_renaming_refl :
  expr_refines_modulo_renaming_refl_statement.
Proof.
  intros e vars conts statics hp rd _. apply refines_modulo_renaming_refl.
Qed.

(* The premise of the relation for expressions does not read the
   expression of the state, so the premise for the first expression is
   that for the second. *)
Theorem expr_refines_modulo_renaming_trans :
  expr_refines_modulo_renaming_trans_statement.
Proof.
  intros e1 e2 e3 H12 H23 vars conts statics hp rd Hbound.
  apply (refines_modulo_renaming_trans _
           (State e2 vars conts statics hp rd)).
  - apply H12, Hbound.
  - apply H23. exact Hbound.
Qed.

(* ======================================================================== *)
(* The equivalence                                                          *)
(* ======================================================================== *)

Theorem equivalent_modulo_renaming_refl :
  equivalent_modulo_renaming_refl_statement.
Proof.
  intros s. split; [ reflexivity | ]. split; [ reflexivity | ].
  split; intros w Hw; exists w; split; try exact Hw;
    apply worlds_modulo_renaming_refl.
Qed.

Theorem equivalent_modulo_renaming_sym :
  equivalent_modulo_renaming_sym_statement.
Proof.
  intros s s' (Hwrong & Hdiverges & Hforward & Hbackward).
  split; [ symmetry; exact Hwrong | ].
  split; [ symmetry; exact Hdiverges | ]. split.
  - intros w' Hw'. destruct (Hbackward w' Hw') as (w & Hw & Hsame).
    exists w. split; [ exact Hw | apply worlds_modulo_renaming_sym, Hsame ].
  - intros w Hw. destruct (Hforward w Hw) as (w' & Hw' & Hsame).
    exists w'. split; [ exact Hw' | apply worlds_modulo_renaming_sym, Hsame ].
Qed.

Theorem equivalent_modulo_renaming_trans :
  equivalent_modulo_renaming_trans_statement.
Proof.
  intros s1 s2 s3 (Hwrong12 & Hdiverges12 & Hforward12 & Hbackward12)
    (Hwrong23 & Hdiverges23 & Hforward23 & Hbackward23).
  split; [ rewrite Hwrong12; exact Hwrong23 | ].
  split; [ rewrite Hdiverges12; exact Hdiverges23 | ]. split.
  - intros w1 Hw1. destruct (Hforward12 w1 Hw1) as (w2 & Hw2 & H12).
    destruct (Hforward23 w2 Hw2) as (w3 & Hw3 & H23).
    exists w3. split; [ exact Hw3 | ].
    exact (worlds_modulo_renaming_trans _ _ _ H12 H23).
  - intros w3 Hw3. destruct (Hbackward23 w3 Hw3) as (w2 & Hw2 & H23).
    destruct (Hbackward12 w2 Hw2) as (w1 & Hw1 & H12).
    exists w1. split; [ exact Hw1 | ].
    exact (worlds_modulo_renaming_trans _ _ _ H12 H23).
Qed.

(* Of two states that exit alike, a world that the first leaves is
   answered by a world that the second leaves, with the same exit. *)
Lemma exits_world_of_exits_alike (s s' : state) (w : exit_world) :
  (∀ (k : continuation) (vs : list value) (hp : heap),
     behaves s (Exits k vs hp) -> behaves s' (Exits k vs hp)) ->
  exits_world s w ->
  ∃ w' : exit_world, exits_world s' w' ∧ worlds_modulo_renaming w w'.
Proof.
  intros Hexits Hw.
  pose proof (Hexits _ _ _ (exits_world_exits s w Hw)) as Hexit.
  apply exits_world_behaves in Hexit. destruct Hexit as (st & rd & Hw').
  eexists. split; [ exact Hw' | ]. apply same_exit_modulo_renaming.
  repeat split.
Qed.

Theorem equivalent_modulo_renaming_of_equivalent :
  equivalent_modulo_renaming_of_equivalent_statement.
Proof.
  intros s s' Hequivalent. split; [ apply Hequivalent | ].
  split; [ apply Hequivalent | ]. split.
  - intros w. apply exits_world_of_exits_alike.
    intros k vs hp. apply Hequivalent.
  - intros w' Hw'.
    destruct (exits_world_of_exits_alike s' s w') as (w & Hw & Hsame);
      [ intros k vs hp; apply Hequivalent | exact Hw' | ].
    exists w. split; [ exact Hw | apply worlds_modulo_renaming_sym, Hsame ].
Qed.

Theorem expr_equivalent_modulo_renaming_of_equivalent :
  expr_equivalent_modulo_renaming_of_equivalent_statement.
Proof.
  intros e e' Hequivalent vars conts statics hp rd _.
  apply equivalent_modulo_renaming_of_equivalent, Hequivalent.
Qed.

(* Of two states that are equivalent modulo a renaming, the second
   refines the first modulo a renaming: an exit of the first is answered
   by one of the second, and the second ends only where the first goes
   wrong or exits. *)
Lemma equivalent_modulo_renaming_refines_one (s s' : state) :
  equivalent_modulo_renaming s s' -> refines_modulo_renaming s s'.
Proof.
  intros (Hwrong & _ & Hforward & Hbackward). split; [ exact Hforward | ].
  intros b Hnot Hb. destruct b as [k vs hp | | ].
  - right. apply exits_world_behaves in Hb.
    destruct Hb as (st & rd & Hw').
    destruct (Hbackward _ Hw') as (w & Hw & _). exists w. exact Hw.
  - left. apply Hwrong, Hb.
  - contradiction Hnot. reflexivity.
Qed.

Theorem equivalent_modulo_renaming_refines :
  equivalent_modulo_renaming_refines_statement.
Proof.
  intros s s' Hequivalent. split.
  - apply equivalent_modulo_renaming_refines_one, Hequivalent.
  - apply equivalent_modulo_renaming_refines_one.
    apply equivalent_modulo_renaming_sym, Hequivalent.
Qed.

(* ======================================================================== *)
(* An exit and the exit moved                                               *)
(* ======================================================================== *)

(* An exit and the exit moved by a permutation are the same modulo a
   renaming, in this order and in the other. *)
Lemma exits_modulo_renaming_permuted (q : permutation) (vs : list value)
    (hp : heap) :
  exits_modulo_renaming vs hp (map (permute_value q) vs) (permute_heap q hp).
Proof.
  exists q. split; [ reflexivity | ]. intros l. apply lookup_permute_heap.
Qed.

Lemma exits_modulo_renaming_unpermuted (q : permutation) (vs : list value)
    (hp : heap) :
  exits_modulo_renaming (map (permute_value q) vs) (permute_heap q hp) vs hp.
Proof.
  exists (inverse_permutation q). split.
  - symmetry. apply permute_values_inverse.
  - intros l. rewrite <- (permute_inverse_r q l) at 2.
    rewrite lookup_permute_heap. symmetry. apply option_map_cell_inverse.
Qed.

(* ======================================================================== *)
(* A state and the state moved                                              *)
(* ======================================================================== *)

(* A behaviour that every permutation fixes, going wrong or diverging,
   is one of a state exactly when it is one of the state moved. *)
Lemma behaves_permuted_fixed (p : permutation) (s : state) (b : behaviour) :
  state_locations_bound s ->
  (∀ q : permutation, permute_behaviour q b = b) ->
  behaves s b <-> behaves (permute_state p s) b.
Proof.
  intros Hbound Hfixed. split.
  - intros Hb. destruct (behaves_permuted p s b Hbound Hb) as (q & _ & Hq).
    rewrite Hfixed in Hq. exact Hq.
  - intros Hb.
    destruct
      (behaves_permuted (inverse_permutation p) (permute_state p s) b
         (permute_state_locations_bound p s Hbound) Hb)
      as (q & _ & Hq).
    rewrite Hfixed, (proj1 (permute_state_inverse p s)) in Hq. exact Hq.
Qed.

Theorem permuted_equivalent_modulo_renaming :
  permuted_equivalent_modulo_renaming_statement.
Proof.
  intros p s Hbound.
  split; [ apply behaves_permuted_fixed; [ exact Hbound | reflexivity ] | ].
  split; [ apply behaves_permuted_fixed; [ exact Hbound | reflexivity ] | ].
  split.
  - intros w Hw.
    destruct (exits_world_permuted p s w Hbound Hw) as (q & _ & Hq).
    exists (permute_exit_world q w). split; [ exact Hq | ].
    split; [ reflexivity | ]. apply exits_modulo_renaming_permuted.
  - intros w' Hw'.
    destruct
      (exits_world_permuted (inverse_permutation p) (permute_state p s) w'
         (permute_state_locations_bound p s Hbound) Hw')
      as (q & _ & Hq).
    rewrite (proj1 (permute_state_inverse p s)) in Hq.
    exists (permute_exit_world q w'). split; [ exact Hq | ].
    split; [ reflexivity | ]. apply exits_modulo_renaming_unpermuted.
Qed.

(* ======================================================================== *)
(* The two relations are equivariant                                        *)
(* ======================================================================== *)

(* The source moved refines the source, which refines the target, which
   refines the target moved. *)
Theorem refines_modulo_renaming_equivariant :
  refines_modulo_renaming_equivariant_statement.
Proof.
  intros p source target Hsource Htarget Hrefines.
  apply (refines_modulo_renaming_trans _ source).
  - exact
      (proj2
         (equivalent_modulo_renaming_refines _ _
            (permuted_equivalent_modulo_renaming p source Hsource))).
  - apply (refines_modulo_renaming_trans _ target); [ exact Hrefines | ].
    exact
      (proj1
         (equivalent_modulo_renaming_refines _ _
            (permuted_equivalent_modulo_renaming p target Htarget))).
Qed.

Theorem equivalent_modulo_renaming_equivariant :
  equivalent_modulo_renaming_equivariant_statement.
Proof.
  intros p s s' Hbound Hbound' Hequivalent.
  apply (equivalent_modulo_renaming_trans _ s).
  - apply equivalent_modulo_renaming_sym.
    exact (permuted_equivalent_modulo_renaming p s Hbound).
  - apply (equivalent_modulo_renaming_trans _ s'); [ exact Hequivalent | ].
    exact (permuted_equivalent_modulo_renaming p s' Hbound').
Qed.

(* ======================================================================== *)
(* The heap as a finite map                                                 *)
(* ======================================================================== *)

(* Every location is the image of one under a permutation. *)
Lemma permute_onto (p : permutation) (l' : location) :
  ∃ l : location, l' = permute p l.
Proof.
  exists (permute (inverse_permutation p) l'). symmetry.
  apply permute_inverse_r.
Qed.

(* A location is found in a heap exactly when the heap binds it, or
   binds a location to a cell that holds it. *)
Lemma in_locations_found (h : heap) (l : location) :
  l ∈ locations_found h
  <-> ∃ (l0 : location) (c : cell),
        lookup l0 h = Some c ∧ (l = l0 ∨ l ∈ locations_of_cell c).
Proof.
  unfold locations_found. rewrite in_flat_map. split.
  - intros (l0 & _ & Hin).
    destruct (lookup l0 h) as [c | ] eqn:Hlookup; [ | destruct Hin ].
    exists l0, c. split; [ exact Hlookup | ].
    destruct Hin as [-> | Hin]; [ left; reflexivity | right; exact Hin ].
  - intros (l0 & c & Hlookup & Hin). exists l0. split.
    + apply among_In. rewrite among_domain. unfold is_bound.
      rewrite Hlookup. reflexivity.
    + rewrite Hlookup.
      destruct Hin as [-> | Hin]; [ left; reflexivity | right; exact Hin ].
Qed.

Lemma among_locations_found (h : heap) (l : location) :
  among l (locations_found h) = true
  <-> ∃ (l0 : location) (c : cell),
        lookup l0 h = Some c ∧ (l = l0 ∨ l ∈ locations_of_cell c).
Proof. rewrite among_In. apply in_locations_found. Qed.

(* Two heaps that are the same map have the same locations found. *)
Lemma locations_found_same_map (h h' : heap) (l : location) :
  heap_same_map h h' -> l ∈ locations_found h -> l ∈ locations_found h'.
Proof.
  intros Hsame Hin. apply in_locations_found in Hin.
  destruct Hin as (l0 & c & Hlookup & Hin). apply in_locations_found.
  exists l0, c. split; [ rewrite <- Hsame; exact Hlookup | exact Hin ].
Qed.

(* The locations found in a heap moved are those found in the heap,
   moved. *)
Lemma in_locations_found_permuted (p : permutation) (h : heap)
    (l : location) :
  permute p l ∈ locations_found (permute_heap p h)
  <-> l ∈ locations_found h.
Proof.
  rewrite !in_locations_found. split.
  - intros (l0' & c' & Hlookup & Hin).
    destruct (permute_onto p l0') as (l0 & ->).
    rewrite lookup_permute_heap in Hlookup.
    destruct (lookup l0 h) as [c | ] eqn:Hc; [ | discriminate Hlookup ].
    simpl in Hlookup. injection Hlookup as <-.
    exists l0, c. split; [ exact Hc | ].
    destruct Hin as [Heq | Hin].
    + left. exact (permute_injective p _ _ Heq).
    + right. rewrite locations_of_permuted_cell in Hin.
      apply in_map_iff in Hin. destruct Hin as (l1 & Heq & Hin).
      apply permute_injective in Heq. subst l1. exact Hin.
  - intros (l0 & c & Hlookup & Hin).
    exists (permute p l0), (permute_cell p c). split.
    + rewrite lookup_permute_heap, Hlookup. reflexivity.
    + destruct Hin as [-> | Hin]; [ left; reflexivity | right ].
      rewrite locations_of_permuted_cell. apply in_map, Hin.
Qed.

Theorem heap_map_locations_nominal : heap_map_locations_nominal_statement.
Proof.
  unfold heap_map_locations.
  constructor;
    cbn [Nominal.equal Nominal.apply_renaming Nominal.free_names].
  - intros h l. reflexivity.
  - intros h h' Hsame l. symmetry. apply Hsame.
  - intros h h' h'' Hsame Hsame' l. rewrite Hsame. apply Hsame'.
  - exact (act_identity _ _ heap_laws).
  - exact (act_compose _ _ heap_laws).
  - intros p p' h Hsame. exact (act_same _ _ _ _ _ heap_laws Hsame).
  - intros p h h' Hsame l. destruct (permute_onto p l) as (l0 & ->).
    rewrite !lookup_permute_heap, Hsame. reflexivity.
  - intros p h l. apply eq_iff_eq_true. rewrite !among_In.
    apply in_locations_found_permuted.
  - intros h h' Hsame l. apply eq_iff_eq_true. rewrite !among_In.
    split; apply locations_found_same_map; [ exact Hsame | ].
    intros l0. symmetry. apply Hsame.
  - intros p h Hfixes l. destruct (permute_onto p l) as (l0 & ->).
    rewrite lookup_permute_heap.
    destruct (lookup l0 h) as [c | ] eqn:Hc.
    + (* The location is found, and so are those of its cell: the
         permutation moves none of them. *)
      assert (Hl0 : permute p l0 = l0).
      { apply Hfixes, among_locations_found. exists l0, c.
        split; [ exact Hc | left; reflexivity ]. }
      rewrite Hl0, Hc. simpl. f_equal.
      apply (act_fixes _ _ p c cell_laws). intros name Hname.
      apply Hfixes, among_locations_found. exists l0, c.
      split; [ exact Hc | right ]. apply among_In, Hname.
    + (* A location bound in the heap is not moved, so the location
         moved is not bound either. *)
      simpl. destruct (lookup (permute p l0) h) as [c | ] eqn:Hc';
        [ | reflexivity ].
      assert (Hfixed : permute p (permute p l0) = permute p l0).
      { apply Hfixes, among_locations_found. exists (permute p l0), c.
        split; [ exact Hc' | left; reflexivity ]. }
      apply permute_injective in Hfixed. rewrite Hfixed, Hc in Hc'.
      discriminate Hc'.
Qed.

Theorem exits_modulo_renaming_orbit : exits_modulo_renaming_orbit_statement.
Proof.
  intros vs hp vs' hp'. split.
  - intros (p & Hvalues & Hcells). exists p. split; [ exact Hvalues | ].
    intros l. destruct (permute_onto p l) as (l0 & ->).
    rewrite Hcells, lookup_permute_heap. reflexivity.
  - intros (p & Hvalues & Hsame). exists p. split; [ exact Hvalues | ].
    intros l. rewrite Hsame. apply lookup_permute_heap.
Qed.

(* ======================================================================== *)
(* What the comparison sees and what it does not                            *)
(* ======================================================================== *)

Theorem location_names_not_seen : location_names_not_seen_statement.
Proof.
  intros p vs hp. exists p. split; [ reflexivity | ].
  intros l. apply lookup_permute_heap.
Qed.

Theorem hidden_entry_not_seen : hidden_entry_not_seen_statement.
Proof.
  intros vs hp l c c'. exists identity_permutation. split.
  - symmetry. apply permute_values_identity.
  - intros l0. change (permute identity_permutation l0) with l0.
    rewrite option_map_cell_identity. simpl.
    destruct (Pos.eqb l0 l); reflexivity.
Qed.

Theorem unreached_cell_seen : unreached_cell_seen_statement.
Proof.
  intros l l' c c' Hnone Hdiff (p & _ & Hcells).
  pose proof (Hcells l) as Hcell. simpl in Hcell.
  rewrite Pos.eqb_refl in Hcell. simpl in Hcell.
  destruct (Pos.eqb (permute p l) l'); [ | discriminate Hcell ].
  injection Hcell as Hc'. apply Hdiff. rewrite Hc'. symmetry.
  apply (act_fixes _ _ p c cell_laws). intros name Hname.
  rewrite Hnone in Hname. discriminate Hname.
Qed.

(* ======================================================================== *)
(* Definite runs                                                            *)
(* ======================================================================== *)

(* The world that a state leaves is that of the exit that it behaves
   by. *)
Lemma exits_world_of_behaves (s : state) (k : continuation)
    (vs : list value) (hp : heap) (w : exit_world) :
  behaves s (Exits k vs hp) ->
  exits_world s w ->
  exit_cont w = k ∧ exit_values w = vs ∧ exit_heap w = hp.
Proof.
  intros Hbehaves Hw.
  pose proof (behaviour_unique _ _ _ (exits_world_exits _ _ Hw) Hbehaves)
    as Heq.
  injection Heq as Hk Hvs Hhp. split; [ exact Hk | split; assumption ].
Qed.

(* Two states that exit, with exits that are the same modulo a
   renaming, are equivalent modulo a renaming. *)
Lemma exits_equivalent_modulo_renaming (s s' : state) (k : continuation)
    (vs : list value) (hp : heap) (vs' : list value) (hp' : heap) :
  behaves s (Exits k vs hp) ->
  behaves s' (Exits k vs' hp') ->
  exits_modulo_renaming vs hp vs' hp' ->
  equivalent_modulo_renaming s s'.
Proof.
  intros Hs Hs' Hsame. split; [ | split; [ | split ] ].
  - split; intros Hwrong.
    + pose proof (behaviour_unique _ _ _ Hs Hwrong) as Heq.
      discriminate Heq.
    + pose proof (behaviour_unique _ _ _ Hs' Hwrong) as Heq.
      discriminate Heq.
  - split; intros Hdiverges.
    + pose proof (behaviour_unique _ _ _ Hs Hdiverges) as Heq.
      discriminate Heq.
    + pose proof (behaviour_unique _ _ _ Hs' Hdiverges) as Heq.
      discriminate Heq.
  - intros w Hw.
    destruct (exits_world_of_behaves _ _ _ _ _ Hs Hw) as (Hk & Hvs & Hhp).
    apply exits_world_behaves in Hs'. destruct Hs' as (statics & rd & Hw').
    exists (Exit_world k vs' statics hp' rd). split; [ exact Hw' | ].
    unfold worlds_modulo_renaming. cbn [exit_cont exit_values exit_heap].
    rewrite Hvs, Hhp. split; [ exact Hk | exact Hsame ].
  - intros w' Hw'.
    destruct (exits_world_of_behaves _ _ _ _ _ Hs' Hw') as (Hk & Hvs & Hhp).
    apply exits_world_behaves in Hs. destruct Hs as (statics & rd & Hw).
    exists (Exit_world k vs statics hp rd). split; [ exact Hw | ].
    unfold worlds_modulo_renaming. cbn [exit_cont exit_values exit_heap].
    rewrite Hvs, Hhp. split; [ symmetry; exact Hk | exact Hsame ].
Qed.

(* The state that applies an unbound continuation to no argument, on the
   heap that binds location 2 to a mutable block of tag 0 with no
   field. *)
Definition exit_on_one_cell : state :=
  State (exit_with []) [] [] empty_static_env
    [(2%positive, allocated_cell)] no_reads.

(* The state that allocates that block, at location 2, and then applies
   the same continuation. *)
Definition allocate_then_exit : state :=
  State (Let 1%positive Value unused_allocation (exit_with [])) [] []
    empty_static_env empty_heap no_reads.

Theorem refines_not_equivariant : refines_not_equivariant_statement.
Proof.
  assert (Hsource :
    behaves exit_on_one_cell
      (Exits 1%positive [] [(2%positive, allocated_cell)])).
  { exists 1%nat, no_reads. vm_compute. reflexivity. }
  assert (Htarget :
    behaves allocate_then_exit
      (Exits 1%positive [] [(2%positive, allocated_cell)])).
  { exists 2%nat, no_reads. vm_compute. reflexivity. }
  exists [(2%positive, 5%positive)], exit_on_one_cell, allocate_then_exit.
  split; [ | split; [ | split ] ].
  - intros l Hl. vm_compute in Hl.
    destruct Hl as [<- | []]. vm_compute. reflexivity.
  - apply no_location_bound. reflexivity.
  - split.
    + intros k vs hp Hexit.
      rewrite <- (behaviour_unique _ _ _ Hsource Hexit). exact Htarget.
    + intros b _ Hb. left.
      rewrite <- (behaviour_unique _ _ _ Htarget Hb). exact Hsource.
  - (* Moved, the source exits with the cell at location 5, and the
       target still allocates it at location 2. *)
    intros [Hexits _].
    assert (Hmoved :
      behaves (permute_state [(2%positive, 5%positive)] exit_on_one_cell)
        (Exits 1%positive [] [(5%positive, allocated_cell)])).
    { exists 1%nat, no_reads. vm_compute. reflexivity. }
    assert (Hallocated :
      behaves (permute_state [(2%positive, 5%positive)] allocate_then_exit)
        (Exits 1%positive [] [(2%positive, allocated_cell)])).
    { exists 2%nat, no_reads. vm_compute. reflexivity. }
    pose proof
      (behaviour_unique _ _ _ (Hexits _ _ _ Hmoved) Hallocated) as Heq.
    discriminate Heq.
Qed.

Theorem unused_allocation_seen : unused_allocation_seen_statement.
Proof.
  exists 1%positive, Value, (empty_mutable_block 0), (exit_with []).
  split; [ reflexivity | ]. split.
  { intros Hfree. simpl in Hfree. inversion Hfree. }
  intros Hrefines.
  assert (Hbound :
    state_locations_bound
      (State (Let 1%positive Value (empty_mutable_block 0) (exit_with []))
         [] [] empty_static_env empty_heap no_reads)).
  { apply no_location_bound. reflexivity. }
  destruct (Hrefines _ _ _ _ _ Hbound) as [Hexits _].
  assert (Hsource :
    behaves
      (State (Let 1%positive Value (empty_mutable_block 0) (exit_with []))
         [] [] empty_static_env empty_heap no_reads)
      (Exits 1%positive [] [(2%positive, allocated_cell)])).
  { exists 2%nat, no_reads. vm_compute. reflexivity. }
  assert (Htarget :
    behaves (State (exit_with []) [] [] empty_static_env empty_heap no_reads)
      (Exits 1%positive [] empty_heap)).
  { exists 1%nat, no_reads. vm_compute. reflexivity. }
  apply exits_world_behaves in Hsource.
  destruct Hsource as (statics & rd & Hw).
  destruct (Hexits _ Hw) as (w' & Hw' & _ & p & _ & Hcells).
  destruct (exits_world_of_behaves _ _ _ _ _ Htarget Hw')
    as (_ & _ & Hheap).
  (* The cell at location 2 has no cell to answer it. *)
  specialize (Hcells 2%positive). rewrite Hheap in Hcells.
  vm_compute in Hcells. discriminate Hcells.
Qed.

(* The heaps that the two terms [two_blocks] leave. *)
Definition heap_tag_0_first : heap :=
  [(3%positive, Cell_block Cell_mutable 1%Z []);
   (2%positive, Cell_block Cell_mutable 0%Z [])].

Definition heap_tag_1_first : heap :=
  [(3%positive, Cell_block Cell_mutable 0%Z []);
   (2%positive, Cell_block Cell_mutable 1%Z [])].

Theorem allocations_exchanged : allocations_exchanged_statement.
Proof.
  assert (Hfirst :
    behaves (from_nothing (two_blocks true))
      (Exits 1%positive
         [Value_location 2%positive; Value_location 3%positive]
         heap_tag_0_first)).
  { exists 3%nat, no_reads. vm_compute. reflexivity. }
  assert (Hsecond :
    behaves (from_nothing (two_blocks false))
      (Exits 1%positive
         [Value_location 3%positive; Value_location 2%positive]
         heap_tag_1_first)).
  { exists 3%nat, no_reads. vm_compute. reflexivity. }
  split.
  - apply (exits_equivalent_modulo_renaming _ _ _ _ _ _ _ Hfirst Hsecond).
    (* The swap of the two locations. *)
    exists [(2%positive, 3%positive)]. split; [ reflexivity | ].
    intros l. cbn [permute]. unfold swap.
    destruct (Pos.eqb_spec l 2) as [-> | Hl2]; [ reflexivity | ].
    destruct (Pos.eqb_spec l 3) as [-> | Hl3]; [ reflexivity | ].
    unfold heap_tag_0_first, heap_tag_1_first.
    rewrite !lookup_other by assumption. reflexivity.
  - intros [Hexits _].
    pose proof (behaviour_unique _ _ _ Hsecond (Hexits _ _ _ Hfirst))
      as Heq.
    discriminate Heq.
Qed.

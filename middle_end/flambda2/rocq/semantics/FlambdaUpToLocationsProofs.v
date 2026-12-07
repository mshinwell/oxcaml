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

(* Proofs of the statements of FlambdaUpToLocationsSpec.v. Nothing
   here needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaHeapSpec FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaLocationsSpec FlambdaLocationsProofs FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaExitWorldProofs.
From OxCamlFlambda2 Require Import FlambdaUpToLocationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action, on what the comparison reads                                 *)
(* ======================================================================== *)

Lemma permute_inverse_l (p : permutation) (l : location) :
  permute (inverse_permutation p) (permute p l) = l.
Proof. exact (proj1 (act_inverse _ _ p l laws_of_name)). Qed.

Lemma permute_inverse_r (p : permutation) (l : location) :
  permute p (permute (inverse_permutation p) l) = l.
Proof. exact (proj2 (act_inverse _ _ p l laws_of_name)). Qed.

Lemma permute_compose (second first : permutation) (l : location) :
  permute (compose_permutation second first) l
  = permute second (permute first l).
Proof. exact (act_compose _ _ laws_of_name second first l). Qed.

Lemma permute_values_identity (vs : list value) :
  map (permute_value identity_permutation) vs = vs.
Proof. exact (act_identity _ _ values_laws vs). Qed.

Lemma permute_values_compose (second first : permutation) (vs : list value) :
  map (permute_value (compose_permutation second first)) vs
  = map (permute_value second) (map (permute_value first) vs).
Proof. exact (act_compose _ _ values_laws second first vs). Qed.

Lemma permute_values_inverse (p : permutation) (vs : list value) :
  map (permute_value (inverse_permutation p)) (map (permute_value p) vs) = vs.
Proof. exact (proj1 (act_inverse _ _ p vs values_laws)). Qed.

Lemma locations_of_permuted_values (p : permutation) (vs : list value) :
  locations_of_values (map (permute_value p) vs)
  = map (permute p) (locations_of_values vs).
Proof. exact (act_names _ _ values_laws p vs). Qed.

Lemma locations_of_permuted_cell (p : permutation) (c : cell) :
  locations_of_cell (permute_cell p c) = map (permute p) (locations_of_cell c).
Proof. exact (act_names _ _ cell_laws p c). Qed.

Lemma option_map_cell_identity (o : option cell) :
  option_map (permute_cell identity_permutation) o = o.
Proof.
  destruct o as [c | ]; simpl; [ | reflexivity ].
  rewrite (act_identity _ _ cell_laws). reflexivity.
Qed.

Lemma option_map_cell_compose (second first : permutation) (o : option cell) :
  option_map (permute_cell (compose_permutation second first)) o
  = option_map (permute_cell second) (option_map (permute_cell first) o).
Proof.
  destruct o as [c | ]; simpl; [ | reflexivity ].
  rewrite (act_compose _ _ cell_laws). reflexivity.
Qed.

Lemma option_map_cell_inverse (p : permutation) (o : option cell) :
  option_map (permute_cell (inverse_permutation p))
    (option_map (permute_cell p) o)
  = o.
Proof.
  destruct o as [c | ]; simpl; [ | reflexivity ].
  rewrite (proj1 (act_inverse _ _ p c cell_laws)). reflexivity.
Qed.

(* ======================================================================== *)
(* What the values reach, through the permutation                           *)
(* ======================================================================== *)

Section Reaches.

Variable p : permutation.
Variable vs : list value.
Variables hp hp' : heap.

Hypothesis Hcells :
  ∀ l : location,
    reaches hp vs l ->
    lookup (permute p l) hp' = option_map (permute_cell p) (lookup l hp).

(* What the first values reach, moved, the second reach. *)
Lemma reaches_forward (l : location) :
  reaches hp vs l -> reaches hp' (map (permute_value p) vs) (permute p l).
Proof.
  intros Hl. induction Hl as [l Hin | l l' c Hl IH Hlookup Hin].
  - apply Reaches_value. rewrite locations_of_permuted_values.
    apply in_map, Hin.
  - apply (Reaches_cell _ _ (permute p l) (permute p l') (permute_cell p c)).
    + exact IH.
    + rewrite (Hcells l Hl), Hlookup. reflexivity.
    + rewrite locations_of_permuted_cell. apply in_map, Hin.
Qed.

(* And what the second reach is what the first reach, moved. *)
Lemma reaches_backward (l' : location) :
  reaches hp' (map (permute_value p) vs) l' ->
  reaches hp vs (permute (inverse_permutation p) l').
Proof.
  intros Hl'. induction Hl' as [l' Hin | l1' l' c' Hl1' IH Hlookup Hin].
  - rewrite locations_of_permuted_values in Hin. apply in_map_iff in Hin.
    destruct Hin as (l & <- & Hin). rewrite permute_inverse_l.
    apply Reaches_value, Hin.
  - pose proof (Hcells _ IH) as Hcell.
    rewrite permute_inverse_r, Hlookup in Hcell.
    destruct (lookup (permute (inverse_permutation p) l1') hp) as [c | ]
      eqn:Hc; [ | discriminate Hcell ].
    simpl in Hcell. injection Hcell as Hc'. subst c'.
    rewrite locations_of_permuted_cell in Hin. apply in_map_iff in Hin.
    destruct Hin as (l & <- & Hin). rewrite permute_inverse_l.
    exact (Reaches_cell _ _ _ l c IH Hc Hin).
Qed.

End Reaches.

Theorem reaches_up_to_locations : reaches_up_to_locations_statement.
Proof.
  intros p vs hp hp' Hcells l. split.
  - intros Hl. pose proof (reaches_backward p vs hp hp' Hcells _ Hl) as H.
    rewrite permute_inverse_l in H. exact H.
  - apply reaches_forward, Hcells.
Qed.

(* ======================================================================== *)
(* The comparison is an equivalence                                         *)
(* ======================================================================== *)

Theorem exits_up_to_locations_refl : exits_up_to_locations_refl_statement.
Proof.
  intros vs hp. exists identity_permutation. split.
  - symmetry. apply permute_values_identity.
  - intros l _. change (permute identity_permutation l) with l.
    symmetry. apply option_map_cell_identity.
Qed.

Theorem exits_up_to_locations_sym : exits_up_to_locations_sym_statement.
Proof.
  intros vs hp vs' hp' (p & -> & Hcells). exists (inverse_permutation p).
  split.
  - symmetry. apply permute_values_inverse.
  - intros l' Hl'.
    pose proof (reaches_backward p vs hp hp' Hcells l' Hl') as Hl.
    pose proof (Hcells _ Hl) as Hcell. rewrite permute_inverse_r in Hcell.
    rewrite Hcell. symmetry. apply option_map_cell_inverse.
Qed.

Theorem exits_up_to_locations_trans : exits_up_to_locations_trans_statement.
Proof.
  intros vs1 hp1 vs2 hp2 vs3 hp3 (p1 & -> & Hcells1) (p2 & -> & Hcells2).
  exists (compose_permutation p2 p1). split.
  - symmetry. apply permute_values_compose.
  - intros l Hl. rewrite permute_compose, option_map_cell_compose.
    rewrite (Hcells2 _ (reaches_forward p1 vs1 hp1 hp2 Hcells1 l Hl)).
    rewrite (Hcells1 l Hl). reflexivity.
Qed.

(* ======================================================================== *)
(* [refines] implies it, and it is a preorder                               *)
(* ======================================================================== *)

Theorem same_exit_up_to_locations : same_exit_up_to_locations_statement.
Proof.
  intros w w' (Hcont & Hvalues & Hheap). split; [ exact Hcont | ].
  rewrite <- Hvalues, <- Hheap. apply exits_up_to_locations_refl.
Qed.

Theorem refines_up_to_locations_of_refines :
  refines_up_to_locations_of_refines_statement.
Proof.
  intros source target Hrefines.
  apply (refines_world_weaken same_exit).
  - exact same_exit_up_to_locations.
  - apply refines_world_same, Hrefines.
Qed.

Theorem expr_refines_up_to_locations_of_expr_refines :
  expr_refines_up_to_locations_of_expr_refines_statement.
Proof.
  intros source target Hrefines vars conts statics hp rd _.
  apply refines_up_to_locations_of_refines, Hrefines.
Qed.

Theorem refines_up_to_locations_refl : refines_up_to_locations_refl_statement.
Proof.
  intros s. apply refines_up_to_locations_of_refines, refines_refl.
Qed.

Lemma worlds_up_to_locations_trans (w w' w'' : exit_world) :
  worlds_up_to_locations w w' ->
  worlds_up_to_locations w' w'' ->
  worlds_up_to_locations w w''.
Proof.
  intros (Hcont & Hexits) (Hcont' & Hexits'). split.
  - rewrite Hcont. exact Hcont'.
  - exact (exits_up_to_locations_trans _ _ _ _ _ _ Hexits Hexits').
Qed.

Theorem refines_up_to_locations_trans :
  refines_up_to_locations_trans_statement.
Proof.
  intros s1 s2 s3 H12 H23.
  apply (refines_world_weaken
           (fun w w'' =>
              ∃ w' : exit_world,
                worlds_up_to_locations w w' ∧ worlds_up_to_locations w' w'')).
  - intros w w'' (w' & H & H').
    exact (worlds_up_to_locations_trans w w' w'' H H').
  - exact (refines_world_trans _ _ _ _ _ H12 H23).
Qed.

Theorem expr_refines_up_to_locations_refl :
  expr_refines_up_to_locations_refl_statement.
Proof.
  intros e vars conts statics hp rd _. apply refines_up_to_locations_refl.
Qed.

Theorem expr_refines_up_to_locations_trans :
  expr_refines_up_to_locations_trans_statement.
Proof.
  intros e1 e2 e3 H12 H23 vars conts statics hp rd Hbound.
  apply (refines_up_to_locations_trans _
           (State e2 vars conts statics hp rd)).
  - apply H12, Hbound.
  - apply H23. exact Hbound.
Qed.

(* ======================================================================== *)
(* What it sees and what it does not                                        *)
(* ======================================================================== *)

Theorem garbage_not_observed : garbage_not_observed_statement.
Proof.
  intros vs hp l c Hnot. exists identity_permutation. split.
  - symmetry. apply permute_values_identity.
  - intros l1 Hl1. change (permute identity_permutation l1) with l1.
    rewrite option_map_cell_identity. simpl.
    destruct (Pos.eqb l1 l) eqn:Heq; [ | reflexivity ].
    apply Pos.eqb_eq in Heq. subst l1. contradiction (Hnot Hl1).
Qed.

Theorem location_names_not_observed : location_names_not_observed_statement.
Proof.
  intros p vs hp. exists p. split; [ reflexivity | ].
  intros l _. apply lookup_permute_heap.
Qed.

Theorem behind_a_symbol_not_observed : behind_a_symbol_not_observed_statement.
Proof.
  intros s hp hp'. exists identity_permutation. split; [ reflexivity | ].
  intros l Hl. exfalso.
  induction Hl as [l Hin | l l' c Hl IH Hlookup Hin]; [ | exact IH ].
  simpl in Hin. exact Hin.
Qed.

Theorem aliasing_observed : aliasing_observed_statement.
Proof.
  intros l1 l2 l c Hdiff (p & Hvalues & _). simpl in Hvalues.
  injection Hvalues as H1 H2. apply Hdiff.
  rewrite <- (permute_inverse_l p l1), <- (permute_inverse_l p l2).
  rewrite <- H1, <- H2. reflexivity.
Qed.

Theorem contents_observed : contents_observed_statement.
Proof.
  intros l l' c c' Hnone Hdiff (p & Hvalues & Hcells). simpl in Hvalues.
  injection Hvalues as Hl'.
  assert (Hl : reaches [(l, c)] [Value_location l] l).
  { apply Reaches_value. simpl. left. reflexivity. }
  pose proof (Hcells l Hl) as Hcell. rewrite <- Hl' in Hcell. simpl in Hcell.
  rewrite !Pos.eqb_refl in Hcell. simpl in Hcell.
  injection Hcell as Hc'. apply Hdiff. rewrite Hc'. symmetry.
  apply (act_fixes _ _ p c cell_laws). intros name Hname.
  rewrite Hnone in Hname. discriminate Hname.
Qed.

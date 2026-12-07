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

(* Proofs of the statements of FlambdaValidateStepsObservedSpec.v.
   Nothing here needs review.

   Each statement takes a statement of the model that is proved, of two
   states from one continuation environment of observers, and reads it
   at every such environment: [refines] of the two states gives
   [observed_refines] of the two (FlambdaObserversProofs). The steps that
   remove or add static bindings ask that the names removed occur in no
   continuation, which holds of an observer
   (FlambdaLiftObservedProofs.observers_free_of). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaImportsSpec
  FlambdaObserversSpec FlambdaObserversProofs FlambdaWellFormedSpec
  FlambdaUnusedStaticsSpec FlambdaUnusedHeadStaticsSpec
  FlambdaGuardScopeSpec FlambdaSharedReadsSpec FlambdaKnownSymbolsSpec
  FlambdaKnownSlotsSpec FlambdaSlotsThroughSpec FlambdaClosureOfCodeSpec
  FlambdaUnusedSlotsSpec FlambdaUnusedSlotsObservedSpec FlambdaCopyCodeSpec
  FlambdaHoistCodeSpec FlambdaHoistStaticsSpec
  FlambdaHoistStaticsObservedSpec FlambdaValidateStepsObservedSpec.
From OxCamlFlambda2 Require FlambdaSemanticsLawsProofs
  FlambdaLiftObservedProofs FlambdaUnusedStaticsProofs
  FlambdaUnusedHeadStaticsProofs FlambdaSharedReadsProofs
  FlambdaKnownSymbolsProofs FlambdaKnownSlotsProofs
  FlambdaSlotsThroughProofs FlambdaClosureOfCodeProofs
  FlambdaUnusedSlotsObservedProofs FlambdaCopyCodeProofs
  FlambdaHoistCodeProofs FlambdaHoistStaticsObservedProofs.
Import ListNotations.

(* ======================================================================== *)
(* A unit run on its own                                                    *)
(* ======================================================================== *)

Theorem program_refines_unit_refines :
  program_refines_unit_refines_statement.
Proof.
  intros source target. split; intros Hrefines; exact Hrefines.
Qed.

(* ======================================================================== *)
(* An observer has no static name                                           *)
(* ======================================================================== *)

Theorem observer_free_of : observer_free_of_statement.
Proof. exact FlambdaLiftObservedProofs.observer_free_of. Qed.

Theorem observers_free_of : observers_free_of_statement.
Proof. exact FlambdaLiftObservedProofs.observers_free_of. Qed.

(* The names removed occur nowhere in the environments of a unit that
   starts with no variable, under observers, from a static environment
   free of them. *)
Lemma observers_envs_free_of (D : dropped) (slots : list value_slot)
    (conts : cont_env) (statics : static_env) :
  observers slots conts ->
  statics_free_of D statics = true ->
  envs_free_of D [] conts statics = true.
Proof.
  intros Hobservers Hstatics. unfold envs_free_of.
  rewrite (observers_free_of D slots conts Hobservers), Hstatics.
  reflexivity.
Qed.

(* ======================================================================== *)
(* Static bindings removed or added                                         *)
(* ======================================================================== *)

Theorem drop_statics_refines_under_observers :
  drop_statics_refines_under_observers_statement.
Proof.
  intros slots D e e' statics hp rd Hdrop Hstatics Hheap conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaUnusedStaticsProofs.drop_statics_refines D e e' Hdrop [] conts
           statics hp rd
           (observers_envs_free_of D slots conts statics Hobservers Hstatics)
           Hheap).
Qed.

Theorem drop_head_statics_refines_under_observers :
  drop_head_statics_refines_under_observers_statement.
Proof.
  intros slots D e e' statics hp rd Hdrop Hstatics Hheap Hhead conts
    Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaUnusedHeadStaticsProofs.drop_head_statics_refines_under D e
           e' conts statics hp rd Hdrop
           (observers_envs_free_of D slots conts statics Hobservers Hstatics)
           Hheap Hhead).
Qed.

Theorem add_head_tables_refines_under_observers :
  add_head_tables_refines_under_observers_statement.
Proof.
  intros slots tables e statics hp rd Hstatics Hheap Hhead conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaUnusedHeadStaticsProofs.add_head_tables_refines_under tables
           e conts statics hp rd
           (observers_envs_free_of (tables_dropped tables) slots conts statics
              Hobservers Hstatics)
           Hheap Hhead).
Qed.

(* ======================================================================== *)
(* The guard of scope                                                       *)
(* ======================================================================== *)

Theorem guard_scope_refines_under_observers :
  guard_scope_refines_under_observers_statement.
Proof.
  intros slots statics hp rd f e Hrewrite. unfold guard_scope. cbv zeta.
  match goal with
  | |- context [if ?test then _ else _] => destruct test
  end;
    [ exact Hrewrite | ].
  intros conts _. apply observed_refines_refl.
Qed.

(* ======================================================================== *)
(* The rewrites stated from every environment of observers                  *)
(* ======================================================================== *)

Theorem share_reads_refines_under_observers :
  share_reads_refines_under_observers_statement.
Proof.
  intros held e statics Hgroups Hcode Hclasses conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaSharedReadsProofs.share_reads_refines_observed held e conts
           statics Hgroups Hcode Hclasses Hobservers).
Qed.

Theorem share_static_reads_refines_under_observers :
  share_static_reads_refines_under_observers_statement.
Proof.
  intros imports e conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaSharedReadsProofs.share_static_reads_refines_observed imports
           conts e Hobservers).
Qed.

Theorem fold_known_unit_refines_under_observers :
  fold_known_unit_refines_under_observers_statement.
Proof.
  intros imports e e' Hfold Hfree conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaKnownSymbolsProofs.fold_known_unit_refines_observed imports
           conts e e' Hfold Hfree Hobservers).
Qed.

Theorem read_slots_refines_under_observers :
  read_slots_refines_under_observers_statement.
Proof.
  intros known syms e statics Hclosed Hslots Hcode Hvalues conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaKnownSlotsProofs.read_slots_refines_observed known syms e
           conts statics Hclosed Hslots Hcode Hvalues Hobservers).
Qed.

Theorem read_known_slots_refines_under_observers :
  read_known_slots_refines_under_observers_statement.
Proof.
  intros imports e conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaKnownSlotsProofs.read_known_slots_refines_observed imports
           conts e Hobservers).
Qed.

Theorem read_known_slots_anywhere_refines_under_observers :
  read_known_slots_anywhere_refines_under_observers_statement.
Proof.
  intros imports e conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaKnownSlotsProofs.read_known_slots_anywhere_refines_observed
           imports conts e Hobservers).
Qed.

Theorem read_slots_through_refines_under_observers :
  read_slots_through_refines_under_observers_statement.
Proof.
  intros imports slots e conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaSlotsThroughProofs.read_slots_through_refines_observed
           imports slots conts e Hobservers).
Qed.

Theorem know_own_closures_through_refines_under_observers :
  know_own_closures_through_refines_under_observers_statement.
Proof.
  intros imports slots e conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaSlotsThroughProofs.know_own_closures_through_refines_observed
           imports slots conts e Hobservers).
Qed.

Theorem know_own_closures_refines_under_observers :
  know_own_closures_refines_under_observers_statement.
Proof.
  intros imports slots e conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaClosureOfCodeProofs.know_own_closures_refines_observed
           imports slots conts e Hobservers).
Qed.

Theorem drop_unused_slots_refines_under_observers :
  drop_unused_slots_refines_under_observers_statement.
Proof.
  intros imports dropped e e' Hdrop conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaUnusedSlotsObservedProofs.drop_unused_slots_refines_observed
           imports dropped conts e e' Hdrop Hobservers).
Qed.

Theorem copy_static_code_refines_under_observers :
  copy_static_code_refines_under_observers_statement.
Proof.
  intros imports slots ids symbols e e' Hcopy conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaCopyCodeProofs.copy_static_code_refines_observed imports
           slots ids symbols conts e e' Hcopy Hobservers).
Qed.

Theorem with_copies_refines_under_observers :
  with_copies_refines_under_observers_statement.
Proof.
  intros imports slots copies e conts Hobservers.
  apply refines_gives_observed_refines.
  exact (FlambdaCopyCodeProofs.with_copies_refines_observed imports slots
           copies conts e Hobservers).
Qed.

(* The two equivalences: [equivalent] gives [refines] in each order. *)
Theorem hoist_code_equivalent_under_observers :
  hoist_code_equivalent_under_observers_statement.
Proof.
  intros imports e e' Hhoist.
  split; intros conts Hobservers; apply refines_gives_observed_refines;
    pose proof (FlambdaHoistCodeProofs.hoist_code_equivalent_observed
                  imports conts e e' Hhoist Hobservers)
      as Hequivalent;
    [ | apply FlambdaSemanticsLawsProofs.equivalent_sym in Hequivalent ];
    exact (FlambdaSemanticsLawsProofs.equivalent_refines _ _ Hequivalent).
Qed.

Theorem hoist_statics_equivalent_under_observers :
  hoist_statics_equivalent_under_observers_statement.
Proof.
  intros imports u e e' Hhoist Hfree.
  split; intros conts Hobservers; apply refines_gives_observed_refines;
    pose proof
      (FlambdaHoistStaticsObservedProofs.hoist_statics_equivalent_observed
         imports conts u e e' Hhoist Hfree Hobservers)
      as Hequivalent;
    [ | apply FlambdaSemanticsLawsProofs.equivalent_sym in Hequivalent ];
    exact (FlambdaSemanticsLawsProofs.equivalent_refines _ _ Hequivalent).
Qed.

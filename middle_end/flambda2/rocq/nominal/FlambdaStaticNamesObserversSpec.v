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

(* Renamings of symbols and code ids fix observers and keep their relations.

   A renaming of symbols and code ids ([static_renaming]) permutes each sort
   separately. An observer has no symbol or code id of its own, and the
   machine commutes with renaming. When [observed_refines] compares exit
   values, it asks for equality at a place only if either value is a
   constant or a location. The README.md of middle_end/flambda2/rocq/
   explains the terms observer, world of an exit and refinement.

   In order:
   - every renaming fixes an observer of any list [slots] of value slots;
   - [observed_refines] relates a result and that result renamed, both ways;
   - [worlds_observed slots] relates a world and that world renamed, both
     ways, and is kept where either world is renamed;
   - [refines_world (worlds_observed slots)] is kept where either state is
     renamed;
   - [refines_under_observers slots] is kept where either unit is renamed,
     if the renaming fixes the static environment and the heap given;
   - for two units run from their imports, a renaming that fixes each
     imported symbol may be applied to either unit, for both relations.
   The proofs are in FlambdaStaticNamesObserversProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsStateSpec
  FlambdaSemanticsSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaObserversSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* An observer is fixed                                                     *)
(* ======================================================================== *)

(* Every renaming of symbols and code ids fixes an observer of [slots]. *)
Definition observer_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (c : cont_value),
    observer slots c -> relabel_cont_value r c = c.

(* Every renaming fixes a continuation environment whose entries are
   observers of [slots]. *)
Definition observers_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (conts : cont_env),
    observers slots conts -> relabel_cont_env r conts = conts.

(* ======================================================================== *)
(* A result and the result renamed                                          *)
(* ======================================================================== *)

(* [observed_refines] relates a step result and that result renamed, both
   ways, for every renaming. *)
Definition observed_refines_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (result : step_result),
    observed_refines result (relabel_step_result r result)
    ∧ observed_refines (relabel_step_result r result) result.

(* ======================================================================== *)
(* Two worlds                                                               *)
(* ======================================================================== *)

(* [worlds_observed slots] relates a world and that world renamed, both
   ways. *)
Definition worlds_observed_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (w : exit_world),
    worlds_observed slots w (relabel_exit_world r w)
    ∧ worlds_observed slots (relabel_exit_world r w) w.

(* [worlds_observed slots] relates [w] to [w'] renamed exactly when it
   relates [w] to [w']. *)
Definition worlds_observed_relabel_second_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (w w' : exit_world),
    worlds_observed slots w (relabel_exit_world r w')
    <-> worlds_observed slots w w'.

(* [worlds_observed slots] relates [w] renamed to [w'] exactly when it
   relates [w] to [w']. *)
Definition worlds_observed_relabel_first_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (w w' : exit_world),
    worlds_observed slots (relabel_exit_world r w) w'
    <-> worlds_observed slots w w'.

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

(* The target renamed refines the source, with the worlds of two exits
   related by [worlds_observed slots], exactly when the target does. *)
Definition refines_world_observed_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (source target : state),
    refines_world (worlds_observed slots) source (relabel_state r target)
    <-> refines_world (worlds_observed slots) source target.

(* The target refines the source renamed, with the worlds of two exits
   related by [worlds_observed slots], exactly when it refines the source. *)
Definition refines_world_observed_relabel_source_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (source target : state),
    refines_world (worlds_observed slots) (relabel_state r source) target
    <-> refines_world (worlds_observed slots) source target.

(* ======================================================================== *)
(* Two units under observers                                                *)
(* ======================================================================== *)

(* If the renaming fixes the static environment and the heap that the two
   units are run from, [refines_under_observers slots] holds from [source]
   to [target] renamed exactly when it holds from [source] to [target]. *)
Definition under_observers_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (statics : static_env)
    (hp : heap) (rd : read_record) (source target : expr),
    relabel_static_env r statics = statics ->
    relabel_heap r hp = hp ->
    (refines_under_observers slots statics hp rd source
       (relabel_expr r target)
     <-> refines_under_observers slots statics hp rd source target).

(* Under the same premises, it holds from [source] renamed to [target]
   exactly when it holds from [source] to [target]. *)
Definition under_observers_relabel_source_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (statics : static_env)
    (hp : heap) (rd : read_record) (source target : expr),
    relabel_static_env r statics = statics ->
    relabel_heap r hp = hp ->
    (refines_under_observers slots statics hp rd (relabel_expr r source)
       target
     <-> refines_under_observers slots statics hp rd source target).

(* ======================================================================== *)
(* Two units run from their imports                                         *)
(* ======================================================================== *)

(* If the renaming fixes every symbol in [imports], then, run from the
   imports, the empty heap and no reads, [refines_under_observers slots] holds
   with [after] renamed exactly when it holds of [before] and [after]. *)
Definition unit_under_observers_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot)
    (imports : list (symbol * import_class)) (before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
    (refines_under_observers slots (imports_statics imports) empty_heap
       no_reads before (relabel_expr r after)
     <-> refines_under_observers slots (imports_statics imports) empty_heap
           no_reads before after).

(* Under the same premise, it holds from [before] renamed to [after]
   exactly when it holds from [before] to [after]. *)
Definition unit_under_observers_relabel_source_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot)
    (imports : list (symbol * import_class)) (before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
    (refines_under_observers slots (imports_statics imports) empty_heap
       no_reads (relabel_expr r before) after
     <-> refines_under_observers slots (imports_statics imports) empty_heap
           no_reads before after).

(* If the renaming fixes every symbol in [imports] and the units run on their
   own from [imports], [refines_world (worlds_observed slots)] holds with
   [after] renamed exactly when it holds of [before] and [after]. *)
Definition unit_observed_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot)
    (imports : list (symbol * import_class)) (before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
    (refines_world (worlds_observed slots)
       (State before [] [] (imports_statics imports) empty_heap no_reads)
       (State (relabel_expr r after) [] [] (imports_statics imports)
          empty_heap no_reads)
     <-> refines_world (worlds_observed slots)
           (State before [] [] (imports_statics imports) empty_heap no_reads)
           (State after [] [] (imports_statics imports) empty_heap no_reads)).

(* Under the same premise, [after] refines [before] renamed, with the
   worlds of two exits related by [worlds_observed slots], exactly when it
   refines [before]. *)
Definition unit_observed_relabel_source_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot)
    (imports : list (symbol * import_class)) (before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
    (refines_world (worlds_observed slots)
       (State (relabel_expr r before) [] [] (imports_statics imports)
          empty_heap no_reads)
       (State after [] [] (imports_statics imports) empty_heap no_reads)
     <-> refines_world (worlds_observed slots)
           (State before [] [] (imports_statics imports) empty_heap no_reads)
           (State after [] [] (imports_statics imports) empty_heap no_reads)).

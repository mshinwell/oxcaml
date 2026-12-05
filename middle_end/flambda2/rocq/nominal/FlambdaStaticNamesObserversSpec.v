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

(* The relation of the observers does not see which symbols and which
   code ids a unit names.

   This file is to be reviewed: the statements. It has no definition.

   FlambdaStaticNamesSpec.v has the action of a renaming of symbols and
   of code ids on terms, states and the worlds of exits, and
   FlambdaStaticNamesMachineSpec.v says that the machine commutes with
   it. An observer of a list [slots] of value slots
   (FlambdaObserversSpec.observer) is a way out, or a handler with no
   variable, no continuation and no recursive handler kept with it,
   whose body has no [Let_static], names no symbol and no code id, and
   projects none of [slots]. It can hold a symbol or a closure only
   through the values that it is applied to; it can then load from the
   symbol, project a slot that is not in [slots], or call the closure,
   under the static environment of the exit.

   FlambdaObserversSpec.observed_refines compares two results, from a
   first to a second: an exit of the first is answered by an exit of
   the second by the same continuation, with as many values, equal
   where either is a constant or a location, and a heap that binds the
   same locations in the same order; the second ends only if the first
   exits or goes wrong; where the first goes wrong, nothing is asked of
   the second. At a place where one exit holds a symbol or a closure,
   it asks that the other value is no constant and no location, and
   does not compare the names in the two values.
   FlambdaObserversSpec.worlds_observed at [slots] relates a first
   world to a second where the two exits are by the same continuation
   and, for every observer of [slots], [observed_refines] relates the
   result of the observer applied in the first world to its result
   applied in the second.

   So, in this order:
   - every renaming fixes an observer of any list of value slots;
   - [observed_refines] relates a result to that result renamed, and
     that result renamed to the result;
   - [worlds_observed slots] relates a world to that world renamed, and
     that world renamed to the world; so a renaming of the second
     world, or of the first, keeps [worlds_observed slots] in both
     directions;
   - with the worlds of two exits compared by [worlds_observed slots],
     a renaming of the whole target state, or of the whole source
     state, keeps FlambdaExitWorldSpec.refines_world from the source to
     the target in both directions;
   - FlambdaObserversSpec.refines_under_observers at [slots], from a
     static environment and a heap that the renaming fixes, holds from
     a source unit to a target unit exactly when it holds from the
     source to the target renamed, and exactly when it holds from the
     source renamed to the target;
   - for two units run from the imports given, a renaming that fixes
     each imported symbol may be applied to either unit, both for
     [refines_under_observers slots] and for [refines_world] at
     [worlds_observed slots].
   The proofs are in FlambdaStaticNamesObserversProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaStateSpec FlambdaSemanticsSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaObserversSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* An observer is fixed                                                     *)
(* ======================================================================== *)

(* Every renaming of symbols and code ids fixes an observer of [slots].
   A way out holds the name of a continuation only, which the renaming
   does not move. A handler that is an observer keeps no environment,
   and its body holds no symbol and no code id. *)
Definition observer_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (c : cont_value),
    observer slots c -> relabel_cont_value r c = c.

(* So every renaming fixes a continuation environment whose entries are
   observers of [slots]. *)
Definition observers_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (conts : cont_env),
    observers slots conts -> relabel_cont_env r conts = conts.

(* ======================================================================== *)
(* A result and the result renamed                                          *)
(* ======================================================================== *)

(* [observed_refines] relates what a step comes to and the same
   renamed, in both orders, for every renaming. *)
Definition observed_refines_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (result : step_result),
    observed_refines result (relabel_step_result r result)
    ∧ observed_refines (relabel_step_result r result) result.

(* ======================================================================== *)
(* Two worlds                                                               *)
(* ======================================================================== *)

(* [worlds_observed slots] relates a world and that world renamed, in
   both orders. The renaming keeps the continuation of the exit. For
   every observer of [slots], the result of the observer applied in
   the world renamed is its result applied in the world, renamed, and
   [observed_refines] relates the two in both orders. *)
Definition worlds_observed_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (w : exit_world),
    worlds_observed slots w (relabel_exit_world r w)
    ∧ worlds_observed slots (relabel_exit_world r w) w.

(* [worlds_observed slots] relates a first world to a second exactly
   when it relates the first to the second renamed. *)
Definition worlds_observed_relabel_second_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (w w' : exit_world),
    worlds_observed slots w (relabel_exit_world r w')
    <-> worlds_observed slots w w'.

(* [worlds_observed slots] relates a first world to a second exactly
   when it relates the first renamed to the second. *)
Definition worlds_observed_relabel_first_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (w w' : exit_world),
    worlds_observed slots (relabel_exit_world r w) w'
    <-> worlds_observed slots w w'.

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

(* The target refines the source with the worlds of two exits related
   by [worlds_observed slots] exactly when the target renamed refines
   the source so. The two states are any states. *)
Definition refines_world_observed_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (source target : state),
    refines_world (worlds_observed slots) source (relabel_state r target)
    <-> refines_world (worlds_observed slots) source target.

(* The target refines the source with the worlds of two exits related
   by [worlds_observed slots] exactly when the target refines the
   source renamed with the worlds related by [worlds_observed slots]. *)
Definition refines_world_observed_relabel_source_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (source target : state),
    refines_world (worlds_observed slots) (relabel_state r source) target
    <-> refines_world (worlds_observed slots) source target.

(* ======================================================================== *)
(* Two units under observers                                                *)
(* ======================================================================== *)

(* The renaming fixes the static environment and the heap that the two
   units are run from. Then [refines_under_observers] at [slots] holds
   from [source] to [target] renamed exactly when it holds from
   [source] to [target]. On each side, the relation runs the two units
   with every one continuation environment whose entries are observers
   of [slots], and [observed_refines] relates the run of the first
   unit to the run of the second. *)
Definition under_observers_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot) (statics : static_env)
    (hp : heap) (rd : read_record) (source target : expr),
    relabel_static_env r statics = statics ->
    relabel_heap r hp = hp ->
    (refines_under_observers slots statics hp rd source
       (relabel_expr r target)
     <-> refines_under_observers slots statics hp rd source target).

(* Under the same two premises, it holds from [source] renamed to
   [target] exactly when it holds from [source] to [target]. *)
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

(* The renaming fixes each symbol that the two units import. Then, from
   the static environment of the imports, the empty heap and the empty
   read record, [refines_under_observers] at [slots] holds from the
   unit before to the unit after renamed exactly when it holds from
   the unit before to the unit after. *)
Definition unit_under_observers_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot)
    (imports : list (symbol * import_class)) (before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
    (refines_under_observers slots (imports_statics imports) empty_heap
       no_reads before (relabel_expr r after)
     <-> refines_under_observers slots (imports_statics imports) empty_heap
           no_reads before after).

(* Under the same premise, it holds from the unit before renamed to
   the unit after exactly when it holds from the unit before to the
   unit after. *)
Definition unit_under_observers_relabel_source_statement : Prop :=
  ∀ (r : static_renaming) (slots : list value_slot)
    (imports : list (symbol * import_class)) (before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
    (refines_under_observers slots (imports_statics imports) empty_heap
       no_reads (relabel_expr r before) after
     <-> refines_under_observers slots (imports_statics imports) empty_heap
           no_reads before after).

(* The renaming fixes each symbol that the two units import. Each unit
   is run on its own from the static environment of the imports, the
   empty heap and the empty read record. Then the unit after renamed
   refines the unit before with the worlds of two exits related by
   [worlds_observed slots] exactly when the unit after refines the unit
   before so. The statement has no premise that code is closed. *)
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

(* Under the same premise, the unit after refines the unit before
   renamed with the worlds of two exits related by
   [worlds_observed slots] exactly when the unit after refines the unit
   before with the worlds related by [worlds_observed slots]. *)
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

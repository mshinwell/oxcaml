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


(* A verdict of the validation that is accepted gives the relation of
   the observers between the two units.

   This file is to be reviewed: the statements.

   The statements of soundness of FlambdaValidateSpec.validate_unit and
   of FlambdaValidateKnowingSpec.validate_unit_knowing conclude
   FlambdaSemanticsSpec.refines of the two units: at an exit of the
   unit before, the unit after exits by the same continuation with
   equal values and an equal heap, and what a symbol is bound to is not
   compared. The statements here conclude the relation of the
   observers, in the two forms of FlambdaValidateRelatedSpec.v.

   The relation goes from the unit before to the unit after. An
   observer of the value slots [slots] (FlambdaObserversSpec.observer)
   is a way out, or a handler with no variable, no continuation and no
   recursive handler kept with it, whose body has no [Let_static],
   names no symbol and no code id, and projects none of [slots].
   [slots] is the list that the check is given of value slots to
   remove; an observer projects none of them, whether the check
   removes them or not.
   - Under observers (FlambdaObserversSpec.refines_under_observers):
     for every continuation environment whose entries are observers of
     [slots], the two units are run with that one environment, and
     FlambdaObserversSpec.observed_refines relates the run of the unit
     before to the run of the unit after. Where the first goes wrong,
     nothing is asked of the second.
   - At the worlds (FlambdaExitWorldSpec.refines_world at
     FlambdaObserversSpec.worlds_observed): each unit is run on its
     own. Where the unit before exits, the unit after exits by the
     same continuation, and for every observer of [slots], applied to
     each exit under its own static environment and heap,
     [observed_refines] relates the first result to the second. Where
     the unit before diverges, the unit after neither exits nor goes
     wrong. Where the unit before goes wrong, nothing is asked. This
     form asks that the code of the two units is closed
     (FlambdaBindersSpec.code_closed).
   The proofs are in FlambdaValidateObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaValidateSpec
  FlambdaValidateKnowingSpec FlambdaValidateImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* [validate_unit]                                                          *)
(* ======================================================================== *)

(* Take a verdict of [validate_unit] that the test of the imports
   FlambdaValidateImportsSpec.verdict_holds_from accepts at the static
   environment of the imports; the test accepts no [Not_validated].
   From the static environment of the imports, the empty heap and the
   empty read record, [refines_under_observers] at [slots] holds of the
   unit before and the unit after. The statement has no premise that
   code is closed. *)
Definition validate_unit_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before after
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

(* The same at the worlds: where, besides, the code of the two units is
   closed, the unit after refines the unit before with the worlds of
   two exits related by FlambdaObserversSpec.worlds_observed at
   [slots], each unit run on its own from the static environment of the
   imports. *)
Definition validate_unit_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before after
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

(* The counterpart of FlambdaValidateSpec.validate_unit_sound_statement,
   with nothing imported and no test of imports. Where [validate_unit]
   does not answer [Not_validated] and the code of the two units is
   closed, the unit after refines the unit before with the worlds of
   two exits related by [worlds_observed] at [slots], each unit run on
   its own from the empty static environment. *)
Definition validate_unit_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit rounds unused slots G Ls kept before after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* ======================================================================== *)
(* [validate_unit_knowing]                                                  *)
(* ======================================================================== *)

(* The three statements of the second asking, [validate_unit_knowing].
   The two from the imports take its test of the imports,
   FlambdaValidateImportsSpec.verdict_knowing_holds_from. The one from
   the empty static environment asks that the verdict is not
   [Not_validated]. The two at the worlds ask that the code of the two
   units given is closed. The units of each conclusion are the two
   units given, and not the terms that the function makes of them. *)
Definition validate_unit_knowing_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before after
      (validate_unit_knowing rounds unused slots G Ls kept before after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_knowing_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before after
      (validate_unit_knowing rounds unused slots G Ls kept before after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_knowing_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_knowing rounds unused slots G Ls kept before after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

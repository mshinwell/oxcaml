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


(* An accepted verdict of the validation gives the relation of observers.

   For [validate_unit] and for [validate_unit_knowing], the statements here
   conclude the two forms of the relation of observers of
   FlambdaObserversSpec.v, from the term before to the term after:
   - [refines_under_observers]: for every continuation environment of
     observers, [observed_refines] relates the two runs from that
     environment.
   - [refines_world] at [worlds_observed]: each term is run on its own.
     These statements assume that the code of both terms is closed.
   [slots] is the list of value slots that the validation is given to
   remove; an observer projects none of them, whether or not the validation
   removes them. Both forms are stated from the imports, under the test
   [verdict_holds_from] or [verdict_knowing_holds_from]
   (FlambdaValidateImportsSpec.v), and the form at the worlds is also stated
   from the empty static environment.

   The README.md of middle_end/flambda2/rocq/ explains the terms used here,
   including observer, verdict and run on its own. The proofs are in
   FlambdaValidateObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaValidateSpec
  FlambdaValidateKnowingSpec FlambdaValidateImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* [validate_unit]                                                          *)
(* ======================================================================== *)

(* The imports test [verdict_holds_from] rejects [Not_validated]. Where it
   accepts the verdict of [validate_unit], [refines_under_observers] holds at
   [slots] from the imports, the empty heap and the empty read record. *)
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

(* With the same imports test and closed code in both terms, the term after
   refines the term before at the worlds: [refines_world] at
   [worlds_observed], each term run on its own from the imports. *)
Definition validate_unit_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before after
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    (* CR-someday mshinwell: The [code_closed] premises here and in the other
       three statements at the worlds leave out terms whose code is not
       closed. *)
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

(* From the empty static environment, any verdict of [validate_unit] other
   than [Not_validated] gives refinement at the worlds, where both terms have
   closed code. *)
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

(* The three statements for [validate_unit_knowing] conclude the same
   relations. The two from the imports take [verdict_knowing_holds_from]. *)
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

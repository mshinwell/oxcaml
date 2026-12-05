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


(* A verdict that is accepted, of a check that reads, demotes or
   inlines, gives the relation of the observers between the two units.

   This file is to be reviewed: the statements.

   Eight checks ask FlambdaValidateSpec.validate_unit, or
   FlambdaValidateKnowingSpec.validate_unit_knowing, of terms that they
   make of the two units: FlambdaValidateReadingSpec.v reads the known
   arrays in the unit before, FlambdaValidateDemotedSpec.v demotes the
   handlers of the unit after, and FlambdaValidateInliningSpec.v
   inlines chosen calls in the unit before. Each check has here three
   statements of the two units given. The head of
   FlambdaValidateObservedSpec.v says who is an observer of [slots] and
   how two exits are compared. In each form the relation goes from the
   unit before to the unit after, and where the run of the unit before
   goes wrong, nothing is asked of the unit after.
   - [..._under_observers_statement]: where the test of the imports
     accepts the verdict of the check, the two units are run from the
     imports with any one continuation environment of observers of
     [slots], and FlambdaObserversSpec.observed_refines relates the
     first run to the second;
   - [..._observed_statement]: where, besides, the code of the two
     units is closed, each is run on its own from the imports, and
     FlambdaExitWorldSpec.refines_world at
     FlambdaObserversSpec.worlds_observed of [slots] holds of the two;
   - [..._observed_alone_statement]: the same conclusion from the
     empty static environment. It asks that the code of the two units
     is closed, and that the verdict is not [Not_validated] in the
     place of the test of the imports.
   The proofs are in FlambdaValidateWrappersObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaValidateSpec
  FlambdaValidateKnowingSpec FlambdaValidateImportsSpec
  FlambdaValidateReadingSpec FlambdaValidateDemotedSpec
  FlambdaValidateInliningSpec.
Import ListNotations.

(* ======================================================================== *)
(* The checks that read the known arrays                                    *)
(* ======================================================================== *)

(* FlambdaValidateReadingSpec.validate_unit_reading asks [validate_unit]
   of the term that FlambdaValidateReadingSpec.before_read makes of the
   unit before. The test of the imports is of that term and of the
   unit after, as in [validate_unit_reading_verdict_imports_statement]
   of that file. *)
Definition validate_unit_reading_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) after
      (validate_unit_reading rounds unused slots G Ls kept before after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_reading_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) after
      (validate_unit_reading rounds unused slots G Ls kept before after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_reading_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_reading rounds unused slots G Ls kept before after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* The same of the second asking. *)
Definition validate_unit_knowing_reading_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) after
      (validate_unit_knowing_reading rounds unused slots G Ls kept before
       after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_knowing_reading_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) after
      (validate_unit_knowing_reading rounds unused slots G Ls kept before
       after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_knowing_reading_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_knowing_reading rounds unused slots G Ls kept before
       after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* ======================================================================== *)
(* The checks that demote the handlers of the unit after                    *)
(* ======================================================================== *)

(* FlambdaValidateDemotedSpec.validate_unit_demoted asks [validate_unit]
   of the unit before and of the term that
   FlambdaValidateDemotedSpec.after_demoted makes of the unit after. The
   test of the imports is of those two, as in
   [validate_unit_demoted_imports_statement] of that file. *)
Definition validate_unit_demoted_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before (after_demoted after)
      (validate_unit_demoted rounds unused slots G Ls kept before after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_demoted_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before (after_demoted after)
      (validate_unit_demoted rounds unused slots G Ls kept before after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_demoted_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_demoted rounds unused slots G Ls kept before after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* The same of the second asking. *)
Definition validate_unit_knowing_demoted_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before (after_demoted after)
      (validate_unit_knowing_demoted rounds unused slots G Ls kept before
       after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_knowing_demoted_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept before (after_demoted after)
      (validate_unit_knowing_demoted rounds unused slots G Ls kept before
       after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_knowing_demoted_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_knowing_demoted rounds unused slots G Ls kept before
       after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* The same of the check that reads the known arrays and demotes. *)
Definition validate_unit_reading_demoted_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) (after_demoted after)
      (validate_unit_reading_demoted rounds unused slots G Ls kept before
       after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_reading_demoted_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) (after_demoted after)
      (validate_unit_reading_demoted rounds unused slots G Ls kept before
       after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_reading_demoted_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_reading_demoted rounds unused slots G Ls kept before
       after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* The same of its second asking. The name of its first statement has
   [validate_] where the others have [validate_unit_]: the line of the
   definition does not fit otherwise. *)
Definition validate_knowing_reading_demoted_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) (after_demoted after)
      (validate_unit_knowing_reading_demoted rounds unused slots G Ls kept
       before after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_knowing_reading_demoted_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_read rounds G Ls kept before) (after_demoted after)
      (validate_unit_knowing_reading_demoted rounds unused slots G Ls kept
       before after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_knowing_reading_demoted_observed_alone_statement : Prop
  :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_knowing_reading_demoted rounds unused slots G Ls kept
       before after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* ======================================================================== *)
(* The checks that inline chosen calls                                      *)
(* ======================================================================== *)

(* FlambdaValidateInliningSpec.validate_unit_inlining asks
   [validate_unit] of the term that
   FlambdaValidateInliningSpec.before_inlined makes of the unit before.
   The test of the imports is of that term and of the unit after, as in
   [validate_unit_inlining_verdict_imports_statement] of that file. *)
Definition validate_unit_inlining_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (choices : list inlining_choice)
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_inlined choices G Ls before) after
      (validate_unit_inlining choices rounds unused slots G Ls kept before
       after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_inlining_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (choices : list inlining_choice)
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_inlined choices G Ls before) after
      (validate_unit_inlining choices rounds unused slots G Ls kept before
       after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_inlining_observed_alone_statement : Prop :=
  ∀ (choices : list inlining_choice) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_inlining choices rounds unused slots G Ls kept before
       after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* The same of the second asking. *)
Definition validate_unit_knowing_inlining_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (choices : list inlining_choice)
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_inlined choices G Ls before) after
      (validate_unit_knowing_inlining choices rounds unused slots G Ls kept
       before after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_knowing_inlining_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (choices : list inlining_choice)
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls kept (before_inlined choices G Ls before) after
      (validate_unit_knowing_inlining choices rounds unused slots G Ls kept
       before after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_knowing_inlining_observed_alone_statement : Prop :=
  ∀ (choices : list inlining_choice) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_knowing_inlining choices rounds unused slots G Ls kept
       before after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

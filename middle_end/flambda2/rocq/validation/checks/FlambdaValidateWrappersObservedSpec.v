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


(* An accepted verdict of eight checks relates the two units by observers.

   Each check runs [validate_unit] (FlambdaValidateSpec.v) on the terms that
   it makes of the two units, either directly or through
   [validate_unit_knowing] (FlambdaValidateKnowingSpec.v), which normalises
   both terms first. FlambdaValidateReadingSpec.v reads the known arrays in
   the unit before, FlambdaValidateDemotedSpec.v demotes the handlers of the
   unit after, and FlambdaValidateInliningSpec.v inlines chosen calls in the
   unit before.
   Each check has three statements here, each from the unit before to the
   unit after:
   - [..._under_observers_statement]: where the test of the imports
     ([verdict_holds_from] or [verdict_knowing_holds_from],
     FlambdaValidateImportsSpec.v) accepts the verdict, the two units, run
     from the imports under any one continuation environment of observers
     of [slots], are related by [observed_refines];
   - [..._observed_statement]: where, besides, the code of the two units is
     closed, the two units, each run on its own from the imports, are
     related by [refines_world] at [worlds_observed slots];
   - [..._observed_alone_statement]: the same from the empty static
     environment, where the code is closed and the verdict is not
     [Not_validated].
   The README.md of middle_end/flambda2/rocq/ explains the terms verdict,
   observer and run on its own. The proofs are in
   FlambdaValidateWrappersObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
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

(* [validate_unit_reading] runs [validate_unit] on [before_read] of the unit
   before and on the unit after; the test of the imports is of the same two
   terms ([validate_unit_reading_verdict_imports_statement]). *)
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

(* The same for [validate_unit_knowing_reading]. *)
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

(* [validate_unit_demoted] runs [validate_unit] on the unit before and on
   [after_demoted] of the unit after; the test of the imports is of the same
   two terms ([validate_unit_demoted_imports_statement]). *)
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

(* The same for [validate_unit_knowing_demoted]. *)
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

(* The same for [validate_unit_reading_demoted], which reads the known
   arrays and demotes the handlers. *)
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

(* The same for [validate_unit_knowing_reading_demoted]. The name of the
   first statement begins with validate_knowing, not validate_unit_knowing,
   so that its line fits in 80 columns. *)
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

(* [validate_unit_inlining] runs [validate_unit] on [before_inlined] of the
   unit before and on the unit after; the test of the imports is of the same
   two terms ([validate_unit_inlining_verdict_imports_statement]). *)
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

(* The same for [validate_unit_knowing_inlining]. *)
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

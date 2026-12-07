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


(* The two checks with copies of code give the relation of the observers.

   [before_copied] (FlambdaValidateCopyingSpec.v) makes a term of the unit
   before: it applies the liftings [Ls] with their rounds ([lifted_steps]),
   then the lifting [L], and tries the copies asked of the code of some sets
   of closures. [validate_unit_copying] and [validate_unit_knowing_copying]
   validate that term against the unit after. The statements conclude the
   relation of the observers, in the forms of FlambdaValidateObservedSpec.v,
   at the value slots [slots] given to a check, and at the empty list of
   value slots for [lifted_steps] and [before_copied]. From the imports, they
   assume that the tests of the imports pass; from the empty static
   environment, that the verdict is not [Not_validated]. The form at the
   worlds assumes that the code of the two units is closed. The README.md of
   middle_end/flambda2/rocq/ explains the terms observer, refinement and run
   on its own. The proofs are in FlambdaValidateCopyingObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaCopyLetsSpec FlambdaValidateSpec
  FlambdaValidateKnowingSpec FlambdaValidateImportsSpec
  FlambdaValidateCopyingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The term that the check makes of the unit before                         *)
(* ======================================================================== *)

(* [lifted_steps] gives [refines_under_observers] from [e] to the term
   made, where its test of the imports [lifted_steps_free_in] passes. *)
Definition lifted_steps_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (avoid : list continuation) (Ls : list lifting) (kept : list code_id)
    (e : expr),
    lifted_steps_free_in (imports_statics imports) rounds avoid Ls kept e
    = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      (lifted_steps rounds avoid Ls kept e).

(* The same for [before_copied], from [before] to the term made, where its
   test of the imports [before_copied_holds_from] passes. *)
Definition before_copied_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat) (G : loopified)
    (Ls : list lifting) (L : lifting) (copies : list let_copy)
    (Ls' : list lifting) (kept : list code_id) (before : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads
      before (before_copied rounds G Ls L copies Ls' kept before).

(* ======================================================================== *)
(* The two checks                                                           *)
(* ======================================================================== *)

(* From the imports, [validate_unit_copying] gives
   [refines_under_observers] from the unit before to the unit after, where
   [before_copied_holds_from] and the test of the verdict pass. *)
Definition validate_unit_copying_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls' kept (before_copied rounds G Ls L copies Ls' kept before) after
      (validate_unit_copying rounds unused slots G Ls L copies Ls' kept before
       after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

(* The same at the worlds, each unit run on its own from the imports, where
   the code of the two units is closed as well. *)
Definition validate_unit_copying_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    verdict_holds_from (imports_statics imports) rounds unused slots G
      Ls' kept (before_copied rounds G Ls L copies Ls' kept before) after
      (validate_unit_copying rounds unused slots G Ls L copies Ls' kept before
       after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

(* From the empty static environment, [validate_unit_copying] gives the
   relation at the worlds where its verdict is not [Not_validated] and the
   code of the two units is closed. *)
Definition validate_unit_copying_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_copying rounds unused slots G Ls L copies Ls' kept before
       after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* The same three statements for [validate_unit_knowing_copying]. Those
   from the imports assume [verdict_knowing_holds_from] of its verdict. *)
Definition validate_unit_knowing_copying_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls' kept (before_copied rounds G Ls L copies Ls' kept before) after
      (validate_unit_knowing_copying rounds unused slots G Ls L copies Ls'
         kept before after)
    = true ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after.

Definition validate_unit_knowing_copying_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots G
      Ls' kept (before_copied rounds G Ls L copies Ls' kept before) after
      (validate_unit_knowing_copying rounds unused slots G Ls L copies Ls'
         kept before after)
    = true ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).

Definition validate_unit_knowing_copying_observed_alone_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_knowing_copying rounds unused slots G Ls L copies Ls' kept
      before after
    <> Not_validated ->
    code_closed before = true ->
    code_closed after = true ->
    refines_world (worlds_observed slots)
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

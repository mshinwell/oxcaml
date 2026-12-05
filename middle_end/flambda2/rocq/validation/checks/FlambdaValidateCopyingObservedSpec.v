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


(* The two checks that copy the code of the sets of closures that a
   [Let] makes give the relation of the observers of [slots], from the
   unit before to the unit after. From the imports, each check gives
   the relation under observers where its two tests of the imports
   pass, and the relation at the worlds where, besides, the code of
   the two units is closed. From the empty static environment, each
   gives the relation at the worlds where its verdict is not
   [Not_validated] and the code of the two units is closed.

   This file is to be reviewed: the statements.

   FlambdaValidateCopyingSpec.before_copied applies
   [demote_full_stub_calls], then [cut_returns []], then
   [loopify_unit G] to the unit before. It applies the liftings [Ls]
   in turn, each followed by its rounds
   (FlambdaValidateCopyingSpec.lifted_steps), and then the lifting [L]
   with no round after it. Last, FlambdaCopyLetsSpec.with_let_copies
   tries the copies asked. [Ls'] gives the rounds continuations that
   they must not name, and nothing else.
   FlambdaValidateCopyingSpec.validate_unit_copying asks
   FlambdaValidateSpec.validate_unit of that term and of the unit
   after. FlambdaValidateCopyingSpec.v states FlambdaSemanticsSpec.refines
   of the two checks and of [before_copied], each unit run on its own
   from its imports, and of [lifted_steps] from the empty static
   environment. Here each conclusion is the relation of the observers;
   the head of FlambdaValidateObservedSpec.v says who is an observer
   of a list of value slots, how two exits are compared, and what the
   two forms of the relation ask. In each form the relation goes from
   the first term to the second, and where the run of the first goes
   wrong, nothing is asked of the second.
   - [lifted_steps] and [before_copied]: where
     FlambdaValidateCopyingSpec.lifted_steps_free_in passes, for the
     first, or FlambdaValidateCopyingSpec.before_copied_holds_from, for
     the second, FlambdaObserversSpec.refines_under_observers at the
     empty list of value slots holds from the term given to the term
     made;
   - the two checks: the three statements that
     FlambdaValidateObservedSpec.v has for [validate_unit], of the two
     units given. The two statements from the imports ask that
     [before_copied_holds_from] passes and that the test of the
     verdict of the check passes.
   The proofs are in FlambdaValidateCopyingObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaCopyLetsSpec FlambdaValidateSpec
  FlambdaValidateKnowingSpec FlambdaValidateImportsSpec
  FlambdaValidateCopyingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The term that the check makes of the unit before                         *)
(* ======================================================================== *)

(* [lifted_steps] makes the liftings of a list in turn, each followed
   by its rounds. Where the test of the imports
   FlambdaValidateCopyingSpec.lifted_steps_free_in passes,
   [refines_under_observers] holds of [e] and the term made, in that
   order, at the empty list of value slots, from the static
   environment of the imports, the empty heap and the empty read
   record. *)
Definition lifted_steps_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (avoid : list continuation) (Ls : list lifting) (kept : list code_id)
    (e : expr),
    lifted_steps_free_in (imports_statics imports) rounds avoid Ls kept e
    = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      (lifted_steps rounds avoid Ls kept e).

(* The same from [before] to the term that [before_copied] makes of
   it, where the test of the imports
   FlambdaValidateCopyingSpec.before_copied_holds_from passes. That
   test asks, for each lifting of [Ls], the test of the lifting on the
   term that it is applied to and the test of its rounds on the term
   that it gives. It asks the test of [L] on the term that those
   rounds leave, which is the term with its loops made where [Ls] is
   empty. It asks nothing of the copies. *)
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

(* [validate_unit_copying] asks [validate_unit] of the term that
   [before_copied] makes of the unit before, and of the unit after,
   with the liftings [Ls']. The two premises are those of
   [validate_unit_copying_verdict_imports_statement] of
   FlambdaValidateCopyingSpec.v, both at the static environment of the
   imports. [before_copied_holds_from] passes on the unit before.
   FlambdaValidateImportsSpec.verdict_holds_from passes, with [Ls'],
   on the term that [before_copied] makes, the unit after, and the
   verdict that [validate_unit_copying] gives of the two units given.
   Then, from the static environment of the imports, the empty heap
   and the empty read record, [refines_under_observers] at [slots]
   holds from the unit before to the unit after. *)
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

(* The same at the worlds. The same two tests pass, and the code of
   the two units given is closed. Each unit is run on its own from the
   static environment of the imports, the empty heap and the empty
   read record. Then FlambdaExitWorldSpec.refines_world at
   FlambdaObserversSpec.worlds_observed of [slots] holds from the
   state of the unit before to the state of the unit after. *)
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

(* The counterpart of
   FlambdaValidateCopyingSpec.validate_unit_copying_sound_statement,
   with nothing imported and no test of imports: where the check does
   not answer [Not_validated] and the code of the two units given is
   closed, the same conclusion holds from the empty static
   environment. *)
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

(* The three statements of the second asking,
   [validate_unit_knowing_copying], with its test of the verdict
   FlambdaValidateImportsSpec.verdict_knowing_holds_from in the two
   statements from the imports. *)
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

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


(* These checks try to inline calls at chosen places before validation.

   This file is to be reviewed: [before_inlined],
   [validate_unit_inlining] and
   [validate_unit_knowing_inlining], which are extracted and run
   by the validation of middle_end/flambda2/tests/semantics/; and the
   statements.

   [validate_unit] (FlambdaValidateSpec.v) is given the code that its
   rounds are not to inline ([kept]), for both terms and every round.
   Simplify chooses call by call, so it can be that no such list makes
   the two terms the same. The rounds rename the term and move its
   parts, so they cannot be given places. Here the caller chooses places
   before the rounds:

   - [inlined_in_turn] gives the calls at the places of each choice in
     turn to [inline_calls_at], which may inline, split or leave each,
     then tries to rename the binders apart ([rename_apart_avoiding]).
     The inlining refuses a call that passes a parameter of the code it
     calls; after the renaming, a later choice may inline such a call;
   - [validate_unit_inlining] and [validate_unit_knowing_inlining] call
     [validate_unit] and [validate_unit_knowing] on the result for the
     term before ([before_inlined]) and on the term after.

   The statements say that a unit validated here refines the unit it
   came from, run on its own, or from its imports where the test of
   FlambdaValidateImportsSpec.v accepts the verdict. They hold whatever
   the choices, a guess of the caller that is not trusted, as
   [inlined_in_turn] refines its input under all environments. The
   README.md of middle_end/flambda2/rocq/ explains refinement and
   verdicts; the proofs are in FlambdaValidateInliningProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaRenameApartSpec FlambdaInlineCallsAtSpec FlambdaValidateSpec
  FlambdaValidateKnowingSpec FlambdaImportsSpec
  FlambdaValidateImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The calls inlined                                                        *)
(* ======================================================================== *)

(* A choice gives the places of the calls to rewrite outside code, and
   those in the body of each piece of code. *)
Definition inlining_choice : Type := (list path * calls_in_code)%type.

(* Each choice gives places in the term as the choices before it leave
   it. After [inline_calls_at] at those places, [rename_apart_avoiding]
   tries to rename the binders apart, with no new name among [avoid]. *)
Fixpoint inlined_in_turn (avoid : list continuation)
    (choices : list inlining_choice) (e : expr) : expr :=
  match choices with
  | [] => e
  | (sites, K) :: choices =>
    inlined_in_turn avoid choices
      (rename_apart_avoiding avoid (inline_calls_at sites K e))
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* This is [inlined_in_turn] on the term before. Its renamings avoid the
   return and exception continuations of the units of the liftings and
   the continuations given for the loops, as in [before_read]. *)
Definition before_inlined (choices : list inlining_choice) (G : loopified)
    (Ls : list lifting) (before : expr) : expr :=
  inlined_in_turn (unit_continuations Ls ++ map snd G) choices before.

Definition validate_unit_inlining (choices : list inlining_choice)
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr) : validation :=
  validate_unit rounds unused slots G Ls kept
    (before_inlined choices G Ls before) after.

(* This is [validate_unit_inlining] with [validate_unit_knowing] in the
   place of [validate_unit]. *)
Definition validate_unit_knowing_inlining (choices : list inlining_choice)
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr) : validation :=
  validate_unit_knowing rounds unused slots G Ls kept
    (before_inlined choices G Ls before) after.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The result of [inlined_in_turn] refines its input under all
   environments. *)
Definition inlined_in_turn_refines_statement : Prop :=
  ∀ (avoid : list continuation) (choices : list inlining_choice)
    (e : expr),
    expr_refines e (inlined_in_turn avoid choices e).

(* A unit that [validate_unit_inlining] validates refines the unit it
   came from, each run on its own. *)
Definition validate_unit_inlining_sound_statement : Prop :=
  ∀ (choices : list inlining_choice) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_inlining choices rounds unused slots G Ls kept
      before after
    <> Not_validated ->
    program_refines before after.

(* The same holds of [validate_unit_knowing_inlining]. *)
Definition validate_unit_knowing_inlining_sound_statement : Prop :=
  ∀ (choices : list inlining_choice) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit_knowing_inlining choices rounds unused slots G Ls
      kept before after
    <> Not_validated ->
    program_refines before after.

(* If [verdict_holds_from] accepts the verdict at the static environment
   of the imports, of the result of [before_inlined] and the term after,
   the unit refines the unit it came from, each run from those imports. *)
Definition validate_unit_inlining_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (choices : list inlining_choice) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G Ls
      kept (before_inlined choices G Ls before) after
      (validate_unit_inlining choices rounds unused slots G Ls kept
         before after)
    = true ->
    unit_refines imports before after.

(* The same holds of [validate_unit_knowing_inlining], with
   [verdict_knowing_holds_from]. *)
Definition validate_unit_knowing_inlining_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (choices : list inlining_choice) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused
      slots G Ls kept (before_inlined choices G Ls before) after
      (validate_unit_knowing_inlining choices rounds unused slots G
         Ls kept before after)
    = true ->
    unit_refines imports before after.

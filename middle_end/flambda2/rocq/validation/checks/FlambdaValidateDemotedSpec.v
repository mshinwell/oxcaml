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

(* The validation asked again after demoting the handlers of the term after.

   This file is to be reviewed: [after_demoted],
   [validate_unit_demoted], [validate_unit_knowing_demoted],
   [validate_unit_reading_demoted] and
   [validate_unit_knowing_reading_demoted], which are extracted and run
   by the validation of middle_end/flambda2/tests/semantics/; and the
   statements.

   When normalising the term before, FlambdaValidateSpec.demote_and_tidy
   turns a non-recursive exception handler into an ordinary continuation
   if its name is not already in scope and the body of the binding neither
   binds the name again nor uses it as the exception continuation of a
   call (FlambdaDemoteSpec.demote_handlers), whatever the kinds of the
   raises to it. With debugging information, Simplify keeps such a handler
   if it treats a raise to it as a use that escapes
   (simplify/simplify_common.ml, [apply_cont_use_kind]; discrepancies C5-3
   and C5-4). The normalised term before can then have a jump where the
   term after still has the handler, its trap actions and the raise, and
   the comparison, which tells a trap action from none, can fail. A caller
   asks each function here only of a pair that the function it names
   refuses. The function here asks it again, of the term after with the
   same rewrite ([after_demoted]).

   The rewrite is an equivalence under all environments, so the term after
   as given refines the rewritten term. Each function has the two
   statements of the function it asks, but about the term after as given,
   on the machine of FlambdaSemanticsSpec.v, which goes by names and
   executes no trap action. The README.md of middle_end/flambda2/rocq/
   explains the terms validation, verdict, term before and term after, and
   refines.

   The proofs are in FlambdaValidateDemotedProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaDemoteSpec
  FlambdaValidateSpec FlambdaValidateKnowingSpec FlambdaImportsSpec
  FlambdaValidateImportsSpec FlambdaValidateReadingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The term after, its handlers demoted                                     *)
(* ======================================================================== *)

(* The rewrite with no continuation in scope, as
   FlambdaValidateSpec.demote_and_tidy applies it to the term before. *)
Definition after_demoted (after : expr) : expr := demote_handlers [] after.

(* ======================================================================== *)
(* The functions                                                            *)
(* ======================================================================== *)

Definition validate_unit_demoted (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit rounds unused slots G Ls kept before (after_demoted after).

(* The same for [validate_unit_knowing]. *)
Definition validate_unit_knowing_demoted (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit_knowing rounds unused slots G Ls kept before
    (after_demoted after).

(* The same for the two functions of FlambdaValidateReadingSpec.v, which
   read the known arrays of the term before. *)
Definition validate_unit_reading_demoted (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit_reading rounds unused slots G Ls kept before
    (after_demoted after).

Definition validate_unit_knowing_reading_demoted (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    : validation :=
  validate_unit_knowing_reading rounds unused slots G Ls kept before
    (after_demoted after).

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The term after as given refines the rewritten term, under all
   environments. *)
Definition after_demoted_refines_statement : Prop :=
  ∀ after : expr, expr_refines (after_demoted after) after.

(* If the rewritten term after refines the term before, so does the term
   after as given: for the unit run on its own, and, in the next
   statement, for the unit run from its imports. *)
Definition demoted_program_refines_statement : Prop :=
  ∀ before after : expr,
    program_refines before (after_demoted after) ->
    program_refines before after.

Definition demoted_unit_refines_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (before after : expr),
    unit_refines imports before (after_demoted after) ->
    unit_refines imports before after.

(* A unit that the function here validates refines the unit it came
   from, run on its own. The conclusion is about the term after as
   given. *)
Definition validate_unit_demoted_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_demoted rounds unused slots G Ls kept before after
    <> Not_validated ->
    program_refines before after.

Definition validate_unit_knowing_demoted_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_knowing_demoted rounds unused slots G Ls kept before
      after
    <> Not_validated ->
    program_refines before after.

Definition validate_unit_reading_demoted_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_reading_demoted rounds unused slots G Ls kept before
      after
    <> Not_validated ->
    program_refines before after.

Definition validate_unit_knowing_reading_demoted_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_knowing_reading_demoted rounds unused slots G Ls kept
      before after
    <> Not_validated ->
    program_refines before after.

(* If [verdict_holds_from] accepts the verdict at the static environment
   of the imports, for the two terms that [validate_unit] was given, the
   term after as given refines the term before, each run from those
   imports. *)
Definition validate_unit_demoted_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G Ls
      kept before (after_demoted after)
      (validate_unit_demoted rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.

(* The same for [validate_unit_knowing]. *)
Definition validate_unit_knowing_demoted_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused
      slots G Ls kept before (after_demoted after)
      (validate_unit_knowing_demoted rounds unused slots G Ls kept before
         after)
    = true ->
    unit_refines imports before after.

(* The same for the two functions of FlambdaValidateReadingSpec.v: the
   test is of [before_read] of the term before and of
   [after_demoted after]. *)
Definition validate_unit_reading_demoted_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G Ls
      kept (before_read rounds G Ls kept before) (after_demoted after)
      (validate_unit_reading_demoted rounds unused slots G Ls kept before
         after)
    = true ->
    unit_refines imports before after.

Definition validate_unit_knowing_reading_demoted_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused
      slots G Ls kept (before_read rounds G Ls kept before)
      (after_demoted after)
      (validate_unit_knowing_reading_demoted rounds unused slots G Ls kept
         before after)
    = true ->
    unit_refines imports before after.

(* ======================================================================== *)
(* A control                                                                *)
(* ======================================================================== *)

Section Control.

Let unit_exn : continuation := 1%positive.
Let leave : continuation := 2%positive.
Let handler : continuation := 3%positive.
Let body : continuation := 4%positive.
Let x : variable := 1%positive.
Let y : variable := 2%positive.

(* [try raise with _ -> result] with its handler installed, as
   FlambdaDemoteSpec.try_raise true is, but with a [Let] in the handler, so
   that neither pair below is of two terms that are the same as given. *)
Definition try_raise_let (result : Z) : expr :=
  Let_cont_non_recursive handler
    (Handler [x] (make_exn_handler_metadata [Value])
       (Let y Value (Simple (Const (Tagged_immediate result)))
          (Apply_cont (Apply_cont_expr leave [Var y] None))))
    (Let_cont_non_recursive body
       (Handler [] (make_handler_metadata [])
          (Apply_cont
             (Apply_cont_expr handler [Const (Tagged_immediate 0%Z)]
                (Some (Pop handler (Some Regular))))))
       (Apply_cont (Apply_cont_expr body [] (Some (Push handler))))).

(* The validation of a pair, by [validate_unit_demoted] if [demoted] and
   by [validate_unit] if not: ten rounds, nothing removed, a lifting that
   lifts nothing, and no code whose calls are not to be inlined. *)
Definition validate_try (demoted : bool) (before after : expr)
    : validation :=
  (if demoted then validate_unit_demoted else validate_unit) 10
    (Dropped [] []) [] []
    [Lifting (Unit_interface leave unit_exn) [] [] [] [] [] [] [] [] false
       false]
    [] before after.

(* The term after keeps its handler, and the rewrite makes of it the term
   that Simplify leaves where it demotes the handler. [validate_unit]
   refuses the pair and [validate_unit_demoted] accepts it; both units
   exit with 2. *)
Definition kept_handler_validated_statement : Prop :=
  after_demoted (try_raise true) = try_raise false
  ∧ validate_try false (try_raise_let 2) (try_raise true) = Not_validated
  ∧ validate_try true (try_raise_let 2) (try_raise true)
    = Same_once_normalised
  ∧ run 10
      (State (try_raise_let 2) [] [] empty_static_env empty_heap no_reads)
    = Exit leave [Value_const (Tagged_immediate 2)] empty_heap no_reads
  ∧ run 10
      (State (try_raise true) [] [] empty_static_env empty_heap no_reads)
    = Exit leave [Value_const (Tagged_immediate 2)] empty_heap no_reads.

(* A term before that exits with 3 is another program, and
   [validate_unit_demoted] refuses the pair too. *)
Definition kept_handler_wrong_refused_statement : Prop :=
  validate_try true (try_raise_let 3) (try_raise true) = Not_validated
  ∧ run 10
      (State (try_raise_let 3) [] [] empty_static_env empty_heap no_reads)
    = Exit leave [Value_const (Tagged_immediate 3)] empty_heap no_reads
  ∧ run 10
      (State (try_raise true) [] [] empty_static_env empty_heap no_reads)
    = Exit leave [Value_const (Tagged_immediate 2)] empty_heap no_reads.

End Control.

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

(* THE WAY UP OF A RECURSIVE [Let_cont], AT THE ONE CHOICE OF THE
   INDUCTION OVER A TERM (SimplifyExprCorrectSpec.v): the premise
   [correct_up_case] at [is_let_cont_recursive], from the theorem of
   the case ([let_cont_rec_up], SimplifyLetContRecursiveUpProofs.v).
   The statement only; the proof is in
   SimplifyLetContRecursiveUpCorrectProofs.v.

   WHAT THE CHOICE GIVES: its arm of [asks_up] of the recursive
   [Let_cont] is the clause of the case
   ([let_cont_rec_asks_up_clause] of
   SimplifyLetContRecursiveUpClausesSpec.v) and its data of such a
   [Let_cont] are [let_cont_rec_data_of], so the premises of the
   theorem on [asks_up] and the data hold at the choice.

   WHAT THE STATEMENT STILL TAKES, the other premises of the theorem:
   the landed group [simplified_eliminator] at the readings of every
   state; FOUR CLAIMS, ASSUMED ([let_cont_eliminators], which is two,
   and [rebuild_let_cont_text], of SimplifyLetContRebuildCallsSpec.v;
   [simplified_handler_made] of
   SimplifyLetContRecursiveRebuildCallsSpec.v).

   ONE BRANCH. The data of the choice say that the simplified
   expression of a recursive [Let_cont] is of ONE RECURSIVE GROUP:
   the compiler sorts the handlers simplified into groups, and here
   they are one group, and that group is recursive. A [Let_cont]
   whose handlers are sorted into several groups, or into a group
   that is not recursive (a handler that does not call a
   continuation of the group back), IS NOT COVERED: the statement
   takes these data of the simplified expression; and on the way
   down the clause of [asks] asks them of the expression made at the
   end, so the way down is of the same branch.

   WHAT IS ASKED AND NOT SHOWN. The clause of [asks_up]
   (SimplifyLetContRecursiveUpClausesSpec.v, whose head says it in
   full) asks, of the calls of the run, and nothing here shows of a
   run of the compiler:
   - every fact of the states and every reading of an accumulator
     along the path, and the data of the terms inside at the later
     states. (The clause also asks that the answers given avoid each
     continuation of the group, that they are stable in the
     parameters of each handler, and [the_answers_ok] of the terms
     inside under the answers inside: at this choice those four
     follow from [the_answers_ok] of the [Let_cont], which the way up
     is given. SimplifyLetContRecursiveAnswersSpec.v states it.);
   - TWO CONDITIONS TO BE DISCHARGED, at the end. (1) THE GROUP THAT
     THE EXPRESSION MADE READS AS has, for each handler that was
     rebuilt, a handler of the same continuation WITH THE SAME
     PARAMETERS AND METADATA that is a rebuilding of its term (the
     model's [handlers_rebuilt]). The text does not put there the
     handler that its rebuilding handed back: it puts lets and
     phantom bindings around it, and gives it the parameters that
     the rewrite of its continuation keeps. (2) EVERY ENTRY INTO A
     HANDLER THAT WAS REBUILT STARTS IT UNDER ITS ENVIRONMENT (the
     model's [entries_admit]).

   WHAT THE TESTER'S RUNS MET OF THE TWO CONDITIONS (its test 9, run
   2, of 1 December 2026; each set simplified at the default and at
   -O3, and the counts are written "default | -O3").
   ON THE .fl FILES OF ITS SETS. The recursive [Let_cont]s that got
   to the way up were 133 | 177, each of this branch. CONDITION (1)
   DOES NOT HOLD AT 54 | 54 OF THEM. A handler that loses or gains
   parameters, or gets a let around it, is outside this theorem; at
   those 54 the rewrite dropped original parameters that were not
   used, at 30 of them it also kept an extra parameter of unboxing,
   and at 23 of them a let was put around the handler. So condition
   (1) can hold at 79 | 123 of the 133 | 177 and no more. CONDITION
   (2), the part of it that a run can be asked: in the environment
   under which a handler is simplified, the type of a parameter reads
   as the model's unknown type of its kind at 45 | 57 of the 283 |
   371 parameters of the handlers. At 222 | 296 the parameter has a
   subkind that says something, and at 190 | 252 the type there is
   another type than the one the parameter was first given (the
   tester's example: an equation between the parameter and an extra
   parameter of unboxing); every entry into the handler must then
   give values that the type admits, and nothing here shows that.
   ON THE 79 UNITS OF THE STANDARD LIBRARY. The recursive [Let_cont]s
   on the way up were 2132 | 2407, each of this branch. Original
   parameters were dropped at 225 | 226 of them, an extra parameter
   was kept at 30 | 34, and a let was put around the handler at 208 |
   209. The type of a parameter reads as the model's unknown type of
   its kind at 356 | 383 of the 3152 | 3608 parameters of the
   handlers.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require SimplifyLetContRebuildCallsSpec
  SimplifyLetContRecursiveRebuildCallsSpec.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.

(* THE WAY UP, at the choice. *)
Definition simplify_let_cont_recursive_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu :
       ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (good : good_type),
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    SimplifyLetContRebuildCallsSpec.let_cont_eliminators ->
    SimplifyLetContRebuildCallsSpec.rebuild_let_cont_text ->
    SimplifyLetContRecursiveRebuildCallsSpec.simplified_handler_made ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_cont_recursive.

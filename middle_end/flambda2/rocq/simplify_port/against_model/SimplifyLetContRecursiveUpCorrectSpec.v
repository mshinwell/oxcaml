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
   FIVE CLAIMS, ASSUMED: the one field of the landed group
   [simplified_eliminator] ([match_t_parts],
   SimplifyExprFormsSpec.v), at the readings of every state;
   [let_cont_eliminators], which is two, and [rebuild_let_cont_text],
   of SimplifyLetContRebuildCallsSpec.v; [simplified_handler_made] of
   SimplifyLetContRecursiveRebuildCallsSpec.v.

   ONE BRANCH. Among what the data of the choice say
   ([let_cont_rec_data_of]; the head of
   SimplifyLetContRecursiveCorrectSpec.v has the whole): the
   simplified expression of a recursive [Let_cont] is of ONE
   RECURSIVE GROUP: the compiler sorts the handlers simplified into
   groups, and here they are one group, and that group is
   recursive. A [Let_cont] whose handlers are sorted into several
   groups, or into a group that is not recursive (a handler that
   does not call a continuation of the group back), IS NOT COVERED:
   the statement takes these data of the simplified expression; and
   on the way down the clause of [asks] asks them of the expression
   made at the end, where every turn has its [rec_turn_post], so
   the way down is of the same branch.

   WHAT IS ASKED AND NOT SHOWN. The whole is the definition
   ([let_cont_rec_asks_up_clause],
   SimplifyLetContRecursiveUpClausesSpec.v) and the head of that
   file. EACH ITEM BELOW IS A PART of what the clause and the
   predicates that it names ask, of the calls of the run, AND THE
   ITEMS TOGETHER ARE NOT THE WHOLE; nothing here shows them of a
   run of the compiler:
   - TWO CONDITIONS OF THE CLASS OF TERMS: the code of the recursive
     [Let_cont] is closed ([code_closed], the first part of the
     clause); the term of each handler that the loop takes (in
     [rec_up_turn_asks]) and the body (in [rec_up_k_asks]) are
     covered;
   - FOUR PARTS ON THE ANSWERS: [answers_avoid] of each continuation
     of the group and the answers given; [answers_stable] of the
     parameters of each handler of the group and the answers given;
     [answers_ok] of the term of each handler that the loop takes
     (in [rec_up_turn_asks]) and [answers_ok] of the body (in
     [rec_up_k_asks]), these two under [rec_answers_inside] of the
     group and the answers given. At this choice, where [answers_ok]
     is [the_answers_ok], those four follow from [the_answers_ok] of
     the [Let_cont] under the answers given, which the nest of the
     clause supposes: SimplifyLetContRecursiveAnswersSpec.v states
     it;
   - AT THE END, THE LAST PART OF [rec_up_end_asks] (whole). For each
     term that the rebuilt body reads as ([rebuilt_reads]), that is
     a rebuilding of the body under the environment of the
     [Let_cont] and [rec_answers_inside] ([rebuilt_under], at
     [good]), and whose free variables are the names that the
     accumulator handed by the body's rebuilding has
     ([uacc_names]), WHERE EVERY TURN HAS ITS [rec_up_turn_post]:
     there is a group of which seven things hold. The expression
     made READS as the recursive [Let_cont] of that group around the
     term. The accumulator has the names given with the free
     variables of that [Let_cont]. THE CODE OF THAT [Let_cont] IS
     CLOSED. ITS GROUP BINDS NOTHING STATIC IF THE GROUP OF THE TERM
     BINDS NOTHING STATIC ([handlers_bind_statics]). ITS GROUP BINDS
     NO CONTINUATION THAT THE GROUP OF THE TERM DOES NOT BIND. AND
     TWO CONDITIONS THAT ARE TO BE DISCHARGED. (1) The model's
     [handlers_rebuilt], at [good], of the environments of the
     turns ([up_target_after]), [rec_answers_inside], the group of
     the term and that group; it is (whole): for each handler of
     the group of the term whose continuation had a turn, THE GROUP
     THAT THE EXPRESSION MADE READS AS has a handler of the same
     continuation WITH THE SAME PARAMETERS AND METADATA, whose term
     is a rebuilding of its term under the environment of that turn
     and [rec_answers_inside] ([rebuilt_under], at [good]). The text
     does not put there the handler that its rebuilding handed
     back: it puts lets and phantom bindings around it, and gives
     it the parameters that the rewrite of its continuation keeps.
     (2) The model's [entries_admit] (FlambdaModelExitsSpec.v), at
     [good], of the environment of the [Let_cont], the environments
     of the turns, the group of the term and the body.

   WHAT A COUNT ON RUNS MET OF THE TWO CONDITIONS (a count outside
   this tree, of 1 December 2026; each set simplified at the default
   and at -O3, and the counts are written "default | -O3"). NO FLAG
   OF THE JOIN IS NAMED FOR THOSE RUNS. The default flags, at every
   optimisation level, run the binary join and the meet of
   types/meet_and_join.ml, which the model has not (README.md of
   this folder, at the words WHICH JOIN AND WHICH MEET): no count
   under the n-way join is given here.
   ON THE .fl FILES OF THE SETS. The recursive [Let_cont]s that got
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
   another type than the one the parameter was first given (an
   example met: an equation between the parameter and an extra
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
From SimplifyPort.decl Require Flambda Flambda_primitive.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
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
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp :
       ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
       FlambdaModel.named -> Prop)
    (PRt :
       ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
       FlambdaModel.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    SimplifyLetContRebuildCallsSpec.let_cont_eliminators ->
    SimplifyLetContRebuildCallsSpec.rebuild_let_cont_text ->
    SimplifyLetContRecursiveRebuildCallsSpec.simplified_handler_made ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive.

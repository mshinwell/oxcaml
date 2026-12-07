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

(* This file states the way down of [simplify_expr] on a recursive [Let_cont]
   at the choice of the induction over a term: the premise [correct_down_case]
   (SimplifyExprCorrectSpec.v) at [is_let_cont_recursive]. Its proof
   (SimplifyLetContRecursiveCorrectProofs.v) uses [let_cont_rec_down].
   README.md explains the terms reading, contract, the choice and the way down.

   At the choice, the arms for a recursive [Let_cont] on the way down are
   [let_cont_rec_reads_clause] and [let_cont_rec_asks_clause]
   (SimplifyLetContRecursiveClausesSpec.v). The latter asks that each list of
   uses recorded for a continuation held when [simplify_expr] starts is empty.
   Four conditions on what declared calls return select the branch of
   [simplify_let_cont] that the theorem covers: [still_recording_at],
   [not_lifting_out_at] and, at each call of the handler loop, including its
   final call, [no_lifted_continuation_at] and [no_specialization_at]. At the
   end of the loop, if [rec_turn_post] holds for every turn, the clause asks
   [let_cont_rec_data_of] of the simplified expression: its [se_parts] begin
   with a [Let_cont] for one recursive group
   (SimplifyLetContRecursiveUpClausesSpec.v).

   The statement assumes that a continuation held at a state has the same
   reading at every later state of record ([reading_follows] of [cont_of]);
   that the declared [simplify_let_cont] returns as its text on a recursive
   [Let_cont] ([let_cont_rec_text], SimplifyLetContRecursiveDownSpec.v); and
   that [Original_handlers.create_recursive], where it returns, answers
   [Recursive] of its arguments ([create_recursive_answers_constructor]). *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require SimplifyExprStateLawsSpec
  SimplifyLetContRecursiveCallsSpec SimplifyLetContRecursiveDownSpec.
From Simplify.decl Require Flambda Flambda_primitive.
From SimplifyAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.

(* The way down of a recursive [Let_cont], at the choice. *)
Definition simplify_let_cont_recursive_down_correct_statement : Prop :=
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
       ocaml_state -> Simplify.decl.Flambda_primitive.t ->
       FlambdaTermLanguage.named -> Prop)
    (PRt :
       ocaml_state -> Simplify.decl.Flambda.Named.t ->
       FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    SimplifyExprStateLawsSpec.reading_follows (record_states starts)
      (fun s => cont_of (Xs s)) ->
    SimplifyLetContRecursiveDownSpec.let_cont_rec_text
      (record_states starts) ->
    SimplifyLetContRecursiveCallsSpec.create_recursive_answers_constructor ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive.

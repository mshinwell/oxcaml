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

(* This file states the two premises of the induction over a term at a
   [Let_cont] that is not recursive, at the choice of
   SimplifyExprCorrectSpec.v: [correct_down_case] and [correct_up_case]
   with [is_let_cont]. The proofs are in SimplifyLetContCorrectProofs.v.
   README.md explains the terms reading, contract, model, Rocq text of
   Simplify, the choice, the induction over a term and the way down and up.

   At such a [Let_cont] the choice has three forms: the handler put at its
   one use, the handler kept, and the handler kept with extra parameters.
   On the way down it asks one of [let_cont_asks_clause],
   [let_cont_kept_asks_clause] and [let_cont_kept_extra_asks_clause]; on
   the way up it asks [let_cont_asks_up_clause] together with
   [let_cont_kept_or_extra_asks_up_clause].

   The way down assumes that [use_good] implies [good], the law
   [reading_follows] of [cont_of], the claim of text [let_cont_text] and
   three instances of [returns_keep]. The way up assumes
   [simplified_eliminator] at the reading of every state and the claims
   [let_cont_eliminators] and [rebuild_let_cont_text].

   The third statement, [let_cont_answers_ok_inside_statement], is about
   the model alone: under three conditions on the names of a [Let_cont],
   [the_answers_ok] of it gives [the_answers_ok] of its handler's term and
   of its body. This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaNominalSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContDownSpec SimplifyLetContRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContUpSpec.
From Simplify.decl Require Flambda Flambda_primitive.
From SimplifyAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.

(* This statement is the way down at a [Let_cont] that is not recursive,
   at the choice. Three premises are instances of [returns_keep]: a call
   from a state with [ok] that holds its inputs, if it returns, reaches a
   state with [ok] that holds the answer and every value held at the start. *)
Definition simplify_let_cont_down_correct_statement : Prop :=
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
    (forall (tenv : FlambdaTypingEnv.Typing_env.t)
       (statics : FlambdaValueSpec.static_env)
       (valuation : FlambdaSemanticsStateSpec.env),
       SimplifyJoinUseEnvSpec.use_good tenv statics valuation ->
       good tenv statics valuation) ->
    SimplifyLetContDownSpec.let_cont_text (record_states starts) ->
    SimplifyLetContToHandlerTraceSpec.enter_flow_keeps
      (record_states starts) ->
    SimplifyLetContToHandlerTraceSpec.lifting_fold_keeps
      (record_states starts) ->
    SimplifyLetContToKeptHandlerTraceSpec.lifting_types_keep
      (record_states starts) ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont.

(* This statement is the way up at a [Let_cont] that is not recursive, at
   the choice. *)
Definition simplify_let_cont_up_correct_statement : Prop :=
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
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    SimplifyLetContRebuildCallsSpec.let_cont_eliminators ->
    SimplifyLetContRebuildCallsSpec.rebuild_let_cont_text ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont.

(* Under three conditions on binders and closed code, [the_answers_ok] of
   the [Let_cont] implies [the_answers_ok] of its handler's term and of its
   body under [answers_inside] (SimplifyLetContUpClausesSpec.v). *)
Definition let_cont_answers_ok_inside_statement : Prop :=
  forall (k : FlambdaIdentifiers.continuation)
    (params : list FlambdaIdentifiers.variable)
    (metadata : FlambdaTermLanguage.handler_metadata)
    (handler body : FlambdaTermLanguage.expr)
    (after : FlambdaModelExitsSpec.answers),
    the_answers_ok
      (FlambdaTermLanguage.Let_cont_non_recursive k
         (FlambdaTermLanguage.Handler params metadata handler) body)
      after ->
    (forall (l : list FlambdaIdentifiers.variable) (x : FlambdaIdentifiers.variable),
       binds_list handler l \/ binds_list body l ->
       In x l ->
       ~ FlambdaFreeNamesRelationsSpec.var_free_in_handler x
           (FlambdaTermLanguage.Handler params metadata handler)) ->
    FlambdaBindersSpec.code_closed handler = true ->
    (forall k1 : FlambdaIdentifiers.continuation,
       binds_cont handler k1 \/ binds_cont body k1 ->
       ~ FlambdaFreeNamesRelationsSpec.cont_free_in_expr k1 handler) ->
    the_answers_ok handler
      (SimplifyLetContUpClausesSpec.answers_inside k
         (FlambdaTermLanguage.Handler params metadata handler) after)
    /\ the_answers_ok body
         (SimplifyLetContUpClausesSpec.answers_inside k
            (FlambdaTermLanguage.Handler params metadata handler) after).

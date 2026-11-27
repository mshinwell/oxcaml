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


(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY: a closed instance that shows
   that premises of the theorem of the way up where the handler is
   inlined at its one use (SimplifyApplyContInlineSpec.v) can hold
   together. The premises said of the model's terms, environments and
   answers hold of one instance with one parameter and one argument, a
   constant. It is not a run of Simplify. For the premises said of the
   compiler's data (the readings, the accumulator, the environment's
   entry) no closed instance is provided here. Tests call the
   compiler's functions on states that they build and decide sampled
   facts of them: that is neither a run of Simplify on a term nor a
   discharge of the contracts or of the premises together.

   THE INSTANCE: the parameter 1 with the argument the tagged immediate
   0, of kind [Value]; the handler and the rebuilt handler the
   application of the continuation 2 to no argument; the answers
   [answers_same]; the start of the handler under the empty typing
   environment, with the property that every valuation has. The mask of
   Simplify's text keeps the one parameter. Any [good] and any [tenv]
   at the application.

   The proofs are in SimplifyApplyContInstancesProofs.v. This file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaMapSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprInlineReadingsSpec.
Import ListNotations.

Definition inline_instance_statement : Prop :=
  forall (good : FlambdaTypingEnv.Typing_env.t ->
                 FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                 Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t),
    let params := [1%positive] in
    let args := [FlambdaModel.Const (FlambdaModel.Tagged_immediate 0%Z)] in
    let mask := SimplifyExprInlineReadingsSpec.own_mask params args in
    let metadata :=
      FlambdaModel.Handler_metadata [FlambdaKindModel.Value]
        [FlambdaKindModel.any_value] false in
    let handler :=
      FlambdaModel.Apply_cont (FlambdaModel.Apply_cont_expr 2%positive [] None)
    in
    FlambdaUnusedParamsSpec.keep mask params = params
    /\ FlambdaMapSpec.distinct params = true
    /\ (forall x : FlambdaModel.variable,
          In x (FlambdaUnusedParamsSpec.keep mask params) ->
          ~ FlambdaNominalSpec.var_free_in_simples x
              (FlambdaUnusedParamsSpec.keep mask args))
    /\ FlambdaModelExitsSpec.application_starts good
         FlambdaModelExitsSpec.good_always params metadata tenv args
         FlambdaTypingEnv.Typing_env.create
    /\ FlambdaModelExitsSpec.answers_stable params
         FlambdaModelExitsSpec.answers_same
    /\ FlambdaModelExitsSpec.rebuilt_under FlambdaModelExitsSpec.good_always
         FlambdaTypingEnv.Typing_env.create FlambdaModelExitsSpec.answers_same
         handler handler.

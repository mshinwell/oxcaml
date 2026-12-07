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


(* The statement here, [inline_instance_statement], gives one closed
   instance at which several premises of
   [rebuild_apply_cont_inlined_statement] (SimplifyApplyContInlineSpec.v)
   hold together: premises about the model's terms, typing environments
   and answers, which say how the rebuilt term may end where the term
   exits. It is not a run of Simplify. README.md explains the term model.

   In the instance, the one parameter is the variable 1 and its argument
   is the constant tagged immediate 0, of kind [Value]. The handler and
   the rebuilt handler are the application of the continuation 2 to no
   arguments. The answers are [answers_same]: the rebuilt term leaves by
   the same exit as the term. The start of the handler is taken under the
   empty typing environment with [good_always], which every valuation
   satisfies.

   For every [good] and [tenv] at the application, the statement
   concludes that [own_mask] keeps the parameter, that the parameters are
   distinct and no kept parameter is free in a kept argument, and that
   [application_starts], [answers_stable] and [rebuilt_under]
   (FlambdaModelExitsSpec.v) hold of the instance.

   The proofs are in SimplifyApplyContInstancesProofs.v. This file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaContainerTypesSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprInlineReadingsSpec.
Import ListNotations.

Definition inline_instance_statement : Prop :=
  forall (good : FlambdaTypingEnv.Typing_env.t ->
                 FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                 Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t),
    let params := [1%positive] in
    let args := [FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 0%Z)] in
    let mask := SimplifyExprInlineReadingsSpec.own_mask params args in
    let metadata :=
      FlambdaTermLanguage.Handler_metadata [FlambdaKind.Value]
        [FlambdaKind.any_value] false in
    let handler :=
      FlambdaTermLanguage.Apply_cont (FlambdaApplyContExpr.Apply_cont_expr 2%positive [] None)
    in
    FlambdaUnusedParamsSpec.keep mask params = params
    /\ FlambdaContainerTypesSpec.distinct params = true
    /\ (forall x : FlambdaIdentifiers.variable,
          In x (FlambdaUnusedParamsSpec.keep mask params) ->
          ~ FlambdaFreeNamesRelationsSpec.var_free_in_simples x
              (FlambdaUnusedParamsSpec.keep mask args))
    /\ FlambdaModelExitsSpec.application_starts good
         FlambdaModelExitsSpec.good_always params metadata tenv args
         FlambdaTypingEnv.Typing_env.create
    /\ FlambdaModelExitsSpec.answers_stable params
         FlambdaModelExitsSpec.answers_same
    /\ FlambdaModelExitsSpec.rebuilt_under FlambdaModelExitsSpec.good_always
         FlambdaTypingEnv.Typing_env.create FlambdaModelExitsSpec.answers_same
         handler handler.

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


(* A lemma of the model about the run of [Get_tag]. It goes with
   FlambdaModelPrimitiveRunsSpec.v, which has the binary primitives and
   defines [never_runs] and [argument_typed]; the proof is in
   FlambdaModelUnaryPrimitiveRunsProofs.v. README.md explains the terms
   model and strictly satisfies.

   [get_tag_of_immediate_runs_statement]: where [Provers.prove_is_int]
   proves that every value of the argument's type is a tagged immediate,
   [Get_tag] of the argument has no value in any state that strictly
   satisfies the environment, on any heap. Simplify gives [Invalid] when
   its own prover returns [Proved true]
   (middle_end/flambda2/simplify/simplify_unary_primitive.ml,
   [simplify_get_tag]). With [never_runs_let_statement], the statement gives
   [FlambdaSimplifyPrimitivesSpec.let_get_tag_of_immediate_statement]: the
   [Let] is equivalent to [Invalid]. The statement rests on two decisions of
   the model: states strictly satisfy the environment (D26), and [Get_tag]
   has no value on a tagged immediate (D5). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaPrimitive.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* [Simplify_unary_primitive.simplify_get_tag]: where the prover proves
   that the argument is a tagged immediate, [Get_tag] of it has no
   value. *)
Definition get_tag_of_immediate_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    argument_typed tenv arg ty ->
    Provers.prove_is_int tenv ty = Some (Proof_of_property.Proved true) ->
    never_runs tenv (Prim (Unary Get_tag) [arg]).

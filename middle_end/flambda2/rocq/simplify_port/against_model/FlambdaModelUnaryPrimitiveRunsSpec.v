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


(* The unary primitives on runs: what a statement of the model about
   the [Let] of a unary primitive says, said of the run of the
   primitive. A lemma of the model. It goes with
   FlambdaModelPrimitiveRunsSpec.v, which has the binary primitives.

   THIS FILE NAMES THE MODEL ONLY, and one file that moves to the model
   with it (FlambdaModelPrimitiveRunsSpec.v, for [never_runs] and
   [argument_typed]). It names no file of Simplify in Rocq. It is in
   this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyPrimitivesSpec.v, and its owner is
   the owner of that file.

   This file is to be reviewed: the one statement.

   What Simplify does. Where it simplifies [Get_tag], Simplify asks the
   prover whether the argument is a tagged immediate. Where the prover
   proves that it is, the result is [Invalid]
   (middle_end/flambda2/simplify/simplify_unary_primitive.ml,
   [simplify_get_tag]).

   What is here. [get_tag_of_immediate_runs_statement]: where
   [Provers.prove_is_int] proves, of the type of the argument, that
   every value of it is a tagged immediate, [Get_tag] of the argument
   has no value in any state that satisfies the environment strictly,
   on any heap ([never_runs]).

   How it stands to the statements of the model.
   - [FlambdaSimplifyPrimitivesSpec.let_get_tag_of_immediate_statement]
     is about the [Let]: it is equivalent to [Invalid]. That follows
     from this statement
     ([FlambdaModelPrimitiveRunsSpec.never_runs_let_statement]).
   - The type is that of [argument_typed]: the type that the
     environment answers for the argument, or for a [Simple] of which
     the argument is the canonical element. That statement of the
     model takes [argument_type], which gives [argument_typed].
   - On a heap, [Get_tag] has a value on a location whose cell is a
     block (FlambdaHeapSpec.exec_unary_on_cell). The premise leaves
     that case out: no value of a type of which the prover proves an
     answer is a location.

   What is assumed is what that statement of the model assumes: the
   states satisfy the environment strictly (decision D26); [Get_tag]
   has no value on a tagged immediate (decision D5).

   Not here: that Simplify asks the prover, and of which type; the
   other answers of the prover, where the primitive stays.

   The proof is in FlambdaModelUnaryPrimitiveRunsProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* [Simplify_unary_primitive.simplify_get_tag]: where the prover proves
   that the argument is a tagged immediate, [Get_tag] of it has no
   value. *)
Definition get_tag_of_immediate_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    argument_typed tenv arg ty ->
    Provers.prove_is_int tenv ty = Some (Proof_of_property.Proved true) ->
    never_runs tenv (Prim (Unary Get_tag) [arg]).

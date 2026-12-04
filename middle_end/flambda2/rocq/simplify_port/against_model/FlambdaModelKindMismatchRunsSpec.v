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


(* A primitive that is not one of the heap, and whose arguments are
   not of the kinds that it takes, has no value: the statement of the
   model about the [Let] of such a primitive, said of the run of the
   primitive. A lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and one file that moves to the model
   with it (FlambdaModelPrimitiveRunsSpec.v, for [never_runs] and
   [argument_typed]). It names no file of Simplify in Rocq. It is in
   this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyPrimitivesSpec.v.

   This file is to be reviewed: the one statement.

   What Simplify does. Before it simplifies a primitive, Simplify
   compares the kind of the type of each argument with the kind that
   the primitive takes there
   (middle_end/flambda2/simplify/simplify_primitive.ml,
   [arg_kind_mismatch]). Where one differs, the result is [Invalid],
   unless the checks of kinds are on: then the compiler stops with a
   fatal error.

   What is here. [kind_mismatch_never_runs_statement]: where the
   primitive is not one of the heap, and the types of its arguments
   are not of the kinds that it takes
   (FlambdaPrimitiveLawsSpec.prim_args_well_kinded answers no of the kinds
   of the types), the primitive has no value in any state that
   satisfies the environment strictly, on any heap
   ([never_runs]). So it is where the arguments are not as many as the
   primitive takes.

   How it stands to the statements of the model.
   - [FlambdaSimplifyPrimitivesSpec.let_prim_kind_mismatch_statement]
     is about the [Let]: it is equivalent to [Invalid]. That follows
     from this statement
     ([FlambdaModelPrimitiveRunsSpec.never_runs_let_statement]). The
     proof of that one shows the fact about the run on its way.
   - The types are those of [argument_typed]: the type that the
     environment answers for the argument, or for a [Simple] of which
     the argument is the canonical element. That statement of the
     model takes [argument_type], which gives [argument_typed].
   - As there, this is not said of a primitive of the heap:
     [prim_args_well_kinded] knows the kinds of the arguments of none
     of them, and answers no whatever they are given, while the
     machine runs them.
   - Of a primitive of regions it is true and says nothing of what
     Simplify does: [prim_args_well_kinded] answers no of each of them
     too, whatever it is given, and the machine of
     FlambdaSemanticsSpec.v gives none of them a value
     (FlambdaPrimitiveModel.v; FlambdaRegionsSpec.v says what they
     do). It is of use of a unary, a binary or a variadic primitive.
     The kinds that one of those takes are
     FlambdaPrimitiveLawsSpec.arg_kind_of_unary_primitive,
     args_kind_of_binary_primitive and
     args_kind_of_variadic_primitive, after the compiler's functions
     of those names.

   What is assumed is what that statement of the model assumes: the
   states satisfy the environment strictly (decision D26); a mismatch
   of kinds is undefined where it is executed (decision D10).

   Not here: that Simplify makes the test, and on which inputs; that
   the kinds of the model are those of the compiler's test.

   The proof is in FlambdaModelKindMismatchRunsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* [Simplify_primitive.arg_kind_mismatch]: where the types of the
   arguments are not of the kinds that the primitive takes, the
   primitive has no value. The primitive is not one of the heap. *)
Definition kind_mismatch_never_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (p : prim) (args : list simple)
    (tys : list flambda_type),
    (∀ q : heap_primitive, p <> Heap q) ->
    Forall2 (argument_typed tenv) args tys ->
    prim_args_well_kinded p (map FlambdaTypeGrammar.kind tys) = false ->
    never_runs tenv (Prim p args).

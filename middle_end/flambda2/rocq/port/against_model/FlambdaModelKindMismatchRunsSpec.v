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


(* This lemma gives a condition under which a primitive has no value in
   the model. Before it simplifies a primitive, Simplify compares the kind
   of the type of each argument with the kind that the primitive takes
   there (middle_end/flambda2/simplify/simplify_primitive.ml,
   [arg_kind_mismatch]). Where one differs, the result is [Invalid], or a
   fatal error if the checks of kinds are on.

   [kind_mismatch_never_runs_statement] takes a primitive that is not one
   of the heap and a type for each argument, as [argument_typed] gives it.
   If [prim_args_well_kinded] rejects their kinds, the primitive has no
   value ([never_runs]). That test checks the number of arguments of a
   unary or binary primitive, and checks the kinds against
   [arg_kind_of_unary_primitive], [args_kind_of_binary_primitive] or
   [args_kind_of_variadic_primitive], after the compiler's functions of
   those names. For a primitive of regions it always gives false, and the
   model's machine gives such a primitive no value. The model's statement
   about the [Let] of such a primitive, [let_prim_kind_mismatch_statement],
   follows from it with [never_runs_let_statement]
   (FlambdaModelPrimitiveRunsSpec.v). It rests on two decisions of the
   model: the states satisfy the environment strictly (D26), and a
   mismatch of kinds is undefined where it is executed (D10).

   The proof is in FlambdaModelKindMismatchRunsProofs.v. README.md explains
   the term model. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* [Simplify_primitive.arg_kind_mismatch]: if [prim_args_well_kinded]
   rejects the kinds of the argument types of a primitive that is not one of
   the heap, it has no value in any state that strictly satisfies [tenv]. *)
Definition kind_mismatch_never_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (p : prim) (args : list simple)
    (tys : list flambda_type),
    (* CR-someday mshinwell: This premise leaves out the primitives of the
       heap: [prim_args_well_kinded] gives false for each of them, whatever
       the kinds of their arguments, while the machine runs them. *)
    (∀ q : heap_primitive, p <> Heap q) ->
    Forall2 (argument_typed tenv) args tys ->
    prim_args_well_kinded p (map FlambdaTypeGrammar.kind tys) = false ->
    never_runs tenv (Prim p args).

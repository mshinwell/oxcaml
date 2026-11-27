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


(* The types that Simplify gives the result of a primitive of tagged
   immediates fit every environment. A lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   is in this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyArithSpec.v, and its owner is the
   owner of that file.

   This file is to be reviewed: the two statements.

   Why. The statements of the model about the meet take, of a type that
   is given to a name, that it fits the environment
   (FlambdaMeetSpec.type_fits): it is well formed, the environment
   binds its variables, its aliases are at the kinds that the
   environment has for their targets, and so are the names of the
   equations inside it. Where a primitive stays, Simplify gives its
   variable a type of the results
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml).

   What is here.
   - [result_types_fit_statement]: the tagged immediates of a list
     ([these_tagged_immediates]), the naked immediates of a list
     ([these_naked_immediates]) and the type of every tagged immediate
     ([any_tagged_immediate]) fit every environment. A list may be
     empty (the type is then bottom) and it may have one number (the
     type is then the alias of the constant).
   - [this_const_fits_statement]: the alias type of a constant, at the
     kind of the constant ([this_const]), fits every environment.

   Not here: the alias type of a [Simple] that is not a constant. It
   fits an environment that has the [Simple], at the kind at which the
   environment has it: that is the lemma [type_fits_alias] of
   types/meet/FlambdaMeetEnvProofs.v. A type that fits an environment
   fits a later one that keeps its variables and the kinds of the
   [Simple]s: [type_fits_kept], same file.

   Nothing is assumed.

   The proofs are in FlambdaModelResultTypesFitProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The types of the results of the arithmetic and of the comparison of
   tagged immediates fit every environment. *)
Definition result_types_fit_statement : Prop :=
  ∀ (tenv : Typing_env.t) (imms : list Z),
    type_fits tenv (these_tagged_immediates imms)
    ∧ type_fits tenv (these_naked_immediates imms)
    ∧ type_fits tenv any_tagged_immediate.

(* The alias type of a constant, at the kind of the constant, fits
   every environment. *)
Definition this_const_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (c : const), type_fits tenv (this_const c).

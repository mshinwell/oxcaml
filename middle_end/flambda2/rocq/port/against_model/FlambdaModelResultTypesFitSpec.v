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


(* Two statements of the model: the types of the tagged and of the naked
   immediates of a list, the type of all tagged immediates, and the alias
   type of a constant fit every typing environment. README.md explains the
   term model.

   The model's statements about the meet require a type given to a name to
   fit the environment ([type_fits], FlambdaMeetSpec.v): the type is well
   formed, the environment binds its free variables, each alias has the
   kind of its target (the kind that the environment gives a name, or the
   kind of a constant), and each name with an equation inside the type has,
   in the environment, the kind of that equation's type. Simplify gives
   such types to the result variables of some primitives
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml).

   The statements assume nothing; the proofs are in
   FlambdaModelResultTypesFitProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* For every list of integers, the types of its tagged and of its naked
   immediates fit every typing environment, and so does the type of all
   tagged immediates. *)
Definition result_types_fit_statement : Prop :=
  ∀ (tenv : Typing_env.t) (imms : list Z),
    type_fits tenv (these_tagged_immediates imms)
    ∧ type_fits tenv (these_naked_immediates imms)
    ∧ type_fits tenv any_tagged_immediate.

(* The alias type of a constant, at the kind of the constant, fits every
   typing environment. *)
Definition this_const_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (c : const), type_fits tenv (this_const c).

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


(* Three lemmas of the model about the argument of a primitive and the
   kind of its type. [argument_typed] (FlambdaModelPrimitiveRunsSpec.v)
   relates an argument of a primitive to the type that Simplify has for
   it: the type of the argument or of a [Simple] whose canonical element
   is the argument. In a well-formed environment whose aliases are kinded,
   the lemmas give three facts: the argument is of the kind of that type
   ([simple_of_kind], types/env/FlambdaTypingEnvKindedSpec.v), the type
   fits the environment ([type_fits], types/meet/FlambdaMeetSpec.v), and
   so does the alias type of the argument itself at that kind.

   [FlambdaTypingEnvRefinementSpec.let_simple_refines_under_statement]
   asks that the [Simple] bound by a [Let] be of the kind at which the
   variable is defined, and the statements about the meet ask that their
   input types fit the environment. [typing_env_well_formed] asks nothing
   of the kinds of two [Simple]s that the aliases make equal. If both such
   [Simple]s have kinds, [aliases_kinded] requires those kinds to agree; it
   is part of [typing_env_fits].

   - [argument_typed_kinded_statement]: the three facts, in a well-formed
     environment whose aliases are kinded.
   - [typing_env_fits_kinded_statement]: [typing_env_fits] implies both of them.
   - [argument_typed_fits_statement]: the three facts, under [typing_env_fits].

   The proofs are in FlambdaModelArgumentFitsProofs.v. README.md explains
   the terms model and canonical element. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* If the environment is well formed and its aliases are kinded, an argument
   typed [ty] by [argument_typed] has the kind of [ty]. Both [ty] and the
   alias type of the argument at that kind fit the environment. *)
Definition argument_typed_kinded_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_well_formed tenv = true ->
    aliases_kinded tenv ->
    argument_typed tenv arg ty ->
    simple_of_kind tenv arg (FlambdaTypeGrammar.kind ty)
    ∧ type_fits tenv ty
    ∧ type_fits tenv (alias_type_of (FlambdaTypeGrammar.kind ty) arg).

(* [typing_env_fits] gives well-formedness and [aliases_kinded]. *)
Definition typing_env_fits_kinded_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv ->
    typing_env_well_formed tenv = true ∧ aliases_kinded tenv.

(* Under [typing_env_fits], the three facts hold for an argument and
   type related by [argument_typed]. *)
Definition argument_typed_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_fits tenv ->
    argument_typed tenv arg ty ->
    simple_of_kind tenv arg (FlambdaTypeGrammar.kind ty)
    ∧ type_fits tenv ty
    ∧ type_fits tenv (alias_type_of (FlambdaTypeGrammar.kind ty) arg).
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


(* This file holds five lemmas of the model about the arguments of a
   primitive, proved in FlambdaModelArgumentInTermsProofs.v. README.md
   explains the terms model and canonical element. A [Simple] may occur in
   terms when [Typing_env.mem_simple] holds of it at the normal name mode: a
   constant always may, and a variable or symbol may when the environment
   binds it at that mode.

   Simplify simplifies each argument of a primitive at the name mode of the
   result variable. In the model, [argument_typed] lets the argument be the
   simple of the given type or the canonical element of that simple at the
   normal name mode. Where the result is one of the arguments, as in x + 0
   on tagged immediates, Simplify gives the variable of the [Let] the alias
   type of that argument
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml). The model's
   statements about the type of the variable of a [Let], such as
   [type_satisfied_in_valuation_statement], ask that every free variable of
   that type may occur in terms ([in_scope_in_terms]). [argument_type] says
   that the argument of the term may occur in terms; the lemmas here say it
   of its canonical element.

   The first two lemmas assume that the environment is well formed
   ([typing_env_well_formed]) and the third that [typing_env_fits] holds of
   it; the last two assume no condition on the environment beyond
   [argument_typed]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaMeetSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* In a well-formed environment, the canonical element of a [Simple] that
   may occur in terms ([canonical_in_terms]) may itself occur in terms. *)
Definition canonical_may_occur_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s canonical : simple),
    typing_env_well_formed tenv = true ->
    canonical_in_terms tenv s canonical ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv canonical = true.

(* In a well-formed environment, an argument that satisfies
   [argument_typed] may occur in terms. *)
Definition argument_typed_may_occur_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_well_formed tenv = true ->
    argument_typed tenv arg ty ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv arg = true.

(* In an environment of which [typing_env_fits] holds, an argument that
   satisfies [argument_typed] may occur in terms. *)
Definition argument_typed_fits_may_occur_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_fits tenv ->
    argument_typed tenv arg ty ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv arg = true.

(* Every free variable of the alias type of an argument that satisfies
   [argument_typed] may occur in terms, whatever the kind of the alias type. *)
Definition argument_typed_alias_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type)
    (kind : flambda_kind) (y : variable),
    argument_typed tenv arg ty ->
    y ∈ free_variables (alias_type_of kind arg) ->
    in_scope_in_terms tenv y.

(* Every free variable of the type of an argument that satisfies
   [argument_typed] may occur in terms: [argument_type_in_scope_statement]
   (FlambdaSimplifyProjectionsSpec.v) for [argument_typed]. *)
Definition argument_typed_type_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type) (y : variable),
    argument_typed tenv arg ty ->
    y ∈ free_variables ty ->
    in_scope_in_terms tenv y.

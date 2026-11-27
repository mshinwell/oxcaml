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


(* The argument of a primitive may occur in terms: in a well-formed
   environment, the canonical element that the environment answers
   for a [Simple] of a term, at the normal name mode, is itself a
   [Simple] that may occur in terms. A lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and one file that moves to the model
   with it (FlambdaModelPrimitiveRunsSpec.v, for [argument_typed]). It
   names no file of Simplify in Rocq. It is in this folder because
   nothing lands outside the folder until the model's stage 140 has
   landed. After that it moves to the model, beside
   simplify/FlambdaSimplifyPrimitivesSpec.v, and its owner is the owner
   of that file.

   This file is to be reviewed: the five statements.

   Why. Where Simplify simplifies a primitive, its arguments are the
   canonical elements of the arguments of the term
   ([argument_typed]). Where the result is one of those arguments
   (the arithmetic of tagged immediates: [x + 0]), Simplify gives the
   variable of the [Let] the alias type of that argument
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml). The
   statements of the model about the type of the variable of a [Let]
   ask that every free variable of the type may occur in terms
   ([in_scope_in_terms], types/env/FlambdaTypingEnvSpec.v:
   [FlambdaModelPrimitiveRunsSpec.type_satisfied_in_valuation_statement]
   has that premise). [argument_type] says that the argument of the
   term may occur in terms. It does not say so of its canonical
   element.

   What is here.
   - [canonical_may_occur_statement]: in a well-formed environment,
     the canonical element of a [Simple] that may occur in terms may
     occur in terms ([Typing_env.mem_simple] at the normal name mode).
   - [argument_typed_may_occur_statement]: so, in a well-formed
     environment, an argument that is typed ([argument_typed]) may
     occur in terms.
   - [argument_typed_fits_may_occur_statement]: the same, of an
     environment that fits ([typing_env_fits],
     types/meet/FlambdaMeetSpec.v), which is well formed.
   - [argument_typed_alias_in_scope_statement]: every free variable
     of the alias type of an argument that is typed, at any kind, may
     occur in terms. It has no premise on the environment: a free
     variable of that type is the argument itself.
   - [argument_typed_type_in_scope_statement]: so may every free
     variable of the type of such an argument. It has no premise on
     the environment either.

   What the conclusions are, and what they are not. They are of two
   forms: a [Simple] is bound at the normal name mode
   ([Typing_env.mem_simple]), and a variable may occur in terms
   ([in_scope_in_terms]). None says that a valuation exists, and none
   says that two kinds agree. The fourth is about the scope of the
   alias type at any kind: it does not say that the alias type fits
   the environment ([type_fits]) at that kind.
   FlambdaModelArgumentFitsSpec.v says at which kind it fits, and it
   asks that the aliases are kinded.

   How it stands to the statements of the model.
   - [FlambdaTypingEnvInvariantSpec.get_canonical_simple_bound_statement]
     is the first statement for [Typing_env.get_canonical_simple_exn],
     at any name mode. This file says it of
     [Typing_env.type_simple_in_term_exn], which is what
     [canonical_in_terms] and [argument_type] are made of.
   - [FlambdaSimplifyProjectionsSpec.argument_type_in_scope_statement]
     is the fifth statement for [argument_type]. The fifth and the
     fourth follow from it.

   Where the premise is used. The first three ask that the environment
   is well formed ([typing_env_well_formed], the test of
   types/env/FlambdaTypingEnvInvariantSpec.v). The proof uses it only
   where the canonical element is a symbol that is not the [Simple]
   asked about: every name that the aliases of a well-formed
   environment speak of is bound. Where the canonical element is a
   variable or a constant the proof uses no premise on the
   environment, and so the last two have none.

   Nothing else is assumed. Not here: the kind of the canonical
   element (FlambdaModelArgumentFitsSpec.v).

   The proofs are in FlambdaModelArgumentInTermsProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaMeetSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* The canonical element that a well-formed environment answers, at the
   normal name mode, for a [Simple] that may occur in terms may occur
   in terms. *)
Definition canonical_may_occur_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s canonical : simple),
    typing_env_well_formed tenv = true ->
    canonical_in_terms tenv s canonical ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv canonical = true.

(* In a well-formed environment, an argument that is typed may occur
   in terms. *)
Definition argument_typed_may_occur_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_well_formed tenv = true ->
    argument_typed tenv arg ty ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv arg = true.

(* The same, of an environment that fits. *)
Definition argument_typed_fits_may_occur_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_fits tenv ->
    argument_typed tenv arg ty ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv arg = true.

(* Every free variable of the alias type of an argument that is typed,
   at any kind, may occur in terms. Nothing is asked of the
   environment. *)
Definition argument_typed_alias_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type)
    (kind : flambda_kind) (y : variable),
    argument_typed tenv arg ty ->
    y ∈ free_variables (alias_type_of kind arg) ->
    in_scope_in_terms tenv y.

(* So may every free variable of the type of such an argument. *)
Definition argument_typed_type_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type) (y : variable),
    argument_typed tenv arg ty ->
    y ∈ free_variables ty ->
    in_scope_in_terms tenv y.

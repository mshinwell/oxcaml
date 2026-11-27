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


(* The argument of a primitive and the kind of its type: in a
   well-formed environment whose aliases are kinded, the argument is
   of the kind of the type that Simplify has for it, and that type
   fits the environment. A lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and one file that moves to the model
   with it (FlambdaModelPrimitiveRunsSpec.v, for [argument_typed]). It
   names no file of Simplify in Rocq. It is in this folder because
   nothing lands outside the folder until the model's stage 140 has
   landed. After that it moves to the model, beside
   simplify/FlambdaSimplifyPrimitivesSpec.v, and its owner is the owner
   of that file.

   This file is to be reviewed: the three statements.

   Why. The type that Simplify has for an argument where it simplifies
   a primitive ([argument_typed]) is the alias type of a canonical
   element at the kind of a [Simple] of the term. Where the result of
   Simplify is a [Simple] that is no constant, Simplify gives the
   variable of the [Let] an alias type at the kind of such a type. The
   statement of the model about the environment after such a [Let]
   defines the variable at a kind at which the environment has the
   [Simple] ([simple_of_kind], types/env/FlambdaTypingEnvKindedSpec.v;
   FlambdaTypingEnvRefinementSpec.let_simple_refines_under_statement),
   and the statements about the meet ask that a type fits the
   environment ([type_fits], types/meet/FlambdaMeetSpec.v). That the
   environment has the argument at the kind of its type, and that the
   type fits, do not follow from the test of well-formedness of an
   environment: the test asks nothing of the kinds of two [Simple]s
   that the aliases make equal. The premise that says that they are of
   one kind is [aliases_kinded], of FlambdaTypingEnvKindedSpec.v. It
   is a part of [typing_env_fits], what the statements about the meet
   ask of an environment.

   What is here.
   - [argument_typed_kinded_statement]: in a well-formed environment
     whose aliases are kinded, an argument so typed is of the kind of
     its type; its type fits the environment; and so does the alias
     type of the argument itself at that kind.
   - [typing_env_fits_kinded_statement]: an environment that fits is
     well formed, and its aliases are kinded.
   - [argument_typed_fits_statement]: the three facts of the first
     statement, of an environment that fits.

   How it stands to the statements of the model. For a [Simple] and the
   type that the environment answers for it,
   [FlambdaSimplifySwitchSpec.type_simple_in_term_fits_statement] is
   the second fact, of an environment that fits. This file says it of
   [argument_typed], with the two facts about the kind, and from the
   two parts of [typing_env_fits] that are needed.

   Nothing else is assumed. Not here: that the environments of the
   compiler have [aliases_kinded]. The model does not claim it
   (FlambdaTypingEnvKindedSpec.v, the comment at that definition).

   The proofs are in FlambdaModelArgumentFitsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* In a well-formed environment whose aliases are kinded: an argument
   of a type is of the kind of the type; the type fits the
   environment; the alias type of the argument at that kind fits it
   too. *)
Definition argument_typed_kinded_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_well_formed tenv = true ->
    aliases_kinded tenv ->
    argument_typed tenv arg ty ->
    simple_of_kind tenv arg (FlambdaTypeGrammar.kind ty)
    ∧ type_fits tenv ty
    ∧ type_fits tenv (alias_type_of (FlambdaTypeGrammar.kind ty) arg).

(* An environment that fits is such a one. *)
Definition typing_env_fits_kinded_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv ->
    typing_env_well_formed tenv = true ∧ aliases_kinded tenv.

(* So the three facts hold in an environment that fits. *)
Definition argument_typed_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    typing_env_fits tenv ->
    argument_typed tenv arg ty ->
    simple_of_kind tenv arg (FlambdaTypeGrammar.kind ty)
    ∧ type_fits tenv ty
    ∧ type_fits tenv (alias_type_of (FlambdaTypeGrammar.kind ty) arg).

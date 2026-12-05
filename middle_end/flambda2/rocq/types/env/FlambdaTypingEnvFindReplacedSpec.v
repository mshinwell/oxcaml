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



(* The type that [Typing_env.find] answers for a name after
   [Typing_env.replace_equation] of that name.

   FlambdaTypingEnvOperationsSpec.v states what a lookup in the map
   from names to types answers after [Typing_env.replace_equation].
   This file states what [Typing_env.find] answers, which also tests
   the kind asked for and the bottom flag of the environment.

   - In an environment whose bottom flag is false, after the
     replacement for a name [n] of a type [ty], [Typing_env.find]
     answers [Some ty] for [n] at the kind of [ty], if [n] is a
     symbol, or a variable that has an entry in the map from names to
     types before the replacement.
   - The definition of a variable gives it such an entry. So the same
     holds of a variable that [Typing_env.add_variable_definition]
     defines, at any kind and any name mode, before the replacement.

   The proofs are in FlambdaTypingEnvFindReplacedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
Import ListNotations.

(* The bottom flag of [tenv] is false. If the name [n] is a variable,
   the map from names to types of [tenv] has an entry for it. Then
   [Typing_env.find], in [tenv] after [Typing_env.replace_equation] of
   [n] and the type [ty], answers [Some ty] for [n] at the kind of
   [ty]. *)
Definition find_after_replace_equation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    Typing_env.is_bottom tenv = false ->
    (∀ x : variable,
       n = Name_var x ->
       Keyed.lookup name_eqb n (Typing_env.names_to_types tenv) <> None) ->
    Typing_env.find (Typing_env.replace_equation tenv n ty) n (Some (kind ty))
    = Some ty.

(* The bottom flag of [tenv] is false. [defined] is [tenv] after the
   definition of the variable [x] at a kind and a name mode. Then
   [Typing_env.find], in [defined] after [Typing_env.replace_equation]
   of [Name_var x] and the type [ty], answers [Some ty] for
   [Name_var x] at the kind of [ty]. *)
Definition find_after_equation_of_new_variable_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t) (ty : flambda_type),
    let defined := Typing_env.add_variable_definition tenv x k name_mode in
    Typing_env.is_bottom tenv = false ->
    Typing_env.find (Typing_env.replace_equation defined (Name_var x) ty)
      (Name_var x) (Some (kind ty))
    = Some ty.

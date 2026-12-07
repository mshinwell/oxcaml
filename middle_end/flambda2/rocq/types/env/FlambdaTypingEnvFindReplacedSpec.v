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



(* What [Typing_env.find] answers after [Typing_env.replace_equation].

   FlambdaTypingEnvOperationsSpec.v states what the map from names to
   types ([Typing_env.names_to_types]) holds after the replacement. This
   file states what [Typing_env.find] answers, which also checks the kind
   asked for and whether the environment is bottom. The proofs are in
   FlambdaTypingEnvFindReplacedProofs.v.

   Both statements assume that the environment is not bottom.

   - [find_after_replace_equation_statement]: asked for a name at the
     kind of its new type, [Typing_env.find] answers that type, if the
     name is a symbol or a variable that has an entry in the map.
   - [find_after_equation_of_new_variable_statement]: the same holds of a
     variable that [Typing_env.add_variable_definition] has just defined,
     at any kind and name mode, as its definition gives it an entry. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
Import ListNotations.

(* This statement gives conditions under which looking up [n] at the
   kind of [ty] returns [Some ty] after the replacement. *)
Definition find_after_replace_equation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    Typing_env.is_bottom tenv = false ->
    (∀ x : variable,
       n = Name_var x ->
       Keyed.lookup name_eqb n (Typing_env.names_to_types tenv) <> None) ->
    Typing_env.find (Typing_env.replace_equation tenv n ty) n (Some (kind ty))
    = Some ty.

(* Defining [x] just before the replacement supplies the map entry that
   the first statement requires for a variable. *)
Definition find_after_equation_of_new_variable_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t) (ty : flambda_type),
    let defined := Typing_env.add_variable_definition tenv x k name_mode in
    Typing_env.is_bottom tenv = false ->
    Typing_env.find (Typing_env.replace_equation defined (Name_var x) ty)
      (Name_var x) (Some (kind ty))
    = Some ty.

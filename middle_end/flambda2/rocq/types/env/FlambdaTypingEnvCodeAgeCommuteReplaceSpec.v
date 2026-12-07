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



(* Replacing the type of a name commutes with changing the code age relation.

   The code age relation of a typing environment records, for a code id, the
   code id of its older version, if it has one (FlambdaCodeAgeRelation.v).
   The two statements say that [Typing_env.replace_equation] commutes with
   [Typing_env.with_code_age_relation], which sets the relation, and with
   [Typing_env.add_to_code_age_relation], which records an older code id for
   a newer one when an older one is given. FlambdaTypingEnvCodeAgeCommuteSpec.v
   states the same of the definition of a variable and the addition of an
   alias.

   The proofs are in FlambdaTypingEnvCodeAgeCommuteReplaceProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaCodeAgeRelation FlambdaTypingEnv.
Import ListNotations.

(* Setting the code age relation of [tenv] to [rel] and then replacing the
   type of [name] by [ty] gives the same environment as doing the two in the
   other order. *)
Definition replace_equation_with_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (rel : Code_age_relation.t) (name : name)
    (ty : flambda_type),
    Typing_env.replace_equation (Typing_env.with_code_age_relation tenv rel)
      name ty
    = Typing_env.with_code_age_relation
        (Typing_env.replace_equation tenv name ty) rel.

(* Calling [Typing_env.add_to_code_age_relation] and then
   [Typing_env.replace_equation] gives the same environment as making the
   two calls in the other order. *)
Definition replace_equation_add_to_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id) (name : name) (ty : flambda_type),
    Typing_env.replace_equation
      (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id) name
      ty
    = Typing_env.add_to_code_age_relation
        (Typing_env.replace_equation tenv name ty) new_code_id old_code_id.

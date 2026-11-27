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


(* A typing environment in which meets may be made stays one: four
   steps of the model's typing environment.

   [typing_env_fits] (the model's types/meet/FlambdaMeetSpec.v) is a
   premise of the model's statements about meets and joins. The model
   shows that four steps by which an environment grows keep it. It
   shows the first of the functions of [Meet_env], the second and the
   third as lemmas of a Proofs file (types/meet/FlambdaMeetEnvProofs.v),
   and the fourth with a premise that two other theorems give. Here the
   four are statements about [Typing_env] and [Flambda2_types], with
   the premises of the model's lemmas and no other.
   - [defined_variable_fits_statement]: a variable that is not bound
     is defined ([Typing_env.add_variable_definition]).
   - [replaced_equation_fits_statement]: a name is given a type
     ([Typing_env.replace_equation]). The type fits the environment
     ([type_fits]); the name is of the kind of the type; the type is
     not obviously unknown and not obviously bottom; and if it is an
     alias, the name is not canonical.
   - [added_alias_fits_statement]: two [Simple]s are made equal
     ([Typing_env.add_alias]). Both are canonical, both are bound, and
     they are of one kind.
   - [model_add_equation_kept_statement]: a name is given a type by a
     meet ([Flambda2_types.add_equation]) made with the model's join
     and the choices [repaired_choices]. The conclusion is
     [typing_env_kept] (types/meet/FlambdaMeetKeepsSpec.v): the
     environment answered fits, and what fitted the first, was of a
     kind in it or was bound in it is so in the second.

   What the premises exclude. Of the second statement: a type that is
   obviously unknown (a level drops such an equation, and a variable
   that has just been defined has the unknown type of its kind
   already); a type that is obviously bottom; and an alias type given
   to a canonical name. A variable that has just been defined is
   canonical, so the second statement does not give it an alias type:
   the variable and the [Simple] are made equal by the step of the
   third statement, and the name that this step demotes is the one
   that is then given the alias type (as [add_alias_of_new_variable]
   of types/env/FlambdaTypingEnvExamplesSpec.v does). Of the third
   statement: a [Simple] that has been demoted, and two [Simple]s of
   two kinds. Of the fourth: the choices [compiler_choices]
   (types/meet/FlambdaMeet.v), which differ from [repaired_choices] in
   their three fields; the head of the model's FlambdaMeetKeepsSpec.v
   says that nothing is stated as kept for them.

   Not here. That an environment which the compiler makes is one that
   these steps make: no statement here names Simplify, in Rocq or in
   the compiler. That a type which is given fits ([type_fits]), and
   that the first environment fits. Nothing about values: the model's
   statements of what a state satisfies after such a step are not
   said again here.

   This file names the model only, and it moves to the model with its
   Proofs file. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvKindedSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaJoinEnv FlambdaJoinTypes
  FlambdaJoinMeet.
Import ListNotations.

(* A variable that is not bound is defined. *)
Definition defined_variable_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    typing_env_fits tenv ->
    Typing_env.mem None tenv (Name_var x) = false ->
    typing_env_fits (Typing_env.add_variable_definition tenv x kind name_mode).

(* A name is given a type that fits, of the kind that the name is of,
   that is neither obviously unknown nor obviously bottom, and that is
   not an alias unless the name is not canonical. *)
Definition replaced_equation_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    simple_of_kind tenv (simple_of_name n) (kind ty) ->
    (∀ alias : simple,
       get_alias_opt ty = Some alias ->
       ~ is_canonical (Typing_env.aliases tenv) (simple_of_name n)) ->
    is_obviously_unknown ty = false ->
    is_obviously_bottom ty = false ->
    typing_env_fits (Typing_env.replace_equation tenv n ty).

(* Two canonical elements that are bound and of one kind are made
   equal. *)
Definition added_alias_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) (kind : flambda_kind),
    typing_env_fits tenv ->
    is_canonical (Typing_env.aliases tenv) canonical_element1 ->
    is_canonical (Typing_env.aliases tenv) canonical_element2 ->
    Typing_env.mem_simple None tenv canonical_element1 = true ->
    Typing_env.mem_simple None tenv canonical_element2 = true ->
    simple_of_kind tenv canonical_element1 kind ->
    simple_of_kind tenv canonical_element2 kind ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    typing_env_fits (Typing_env.add_alias_result_t result).

(* A name is given a type by a meet, made with the model's join and
   the choices that the contract of the meet is proved of. *)
Definition model_add_equation_kept_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (fuel : nat) (tenv tenv' : Typing_env.t) (n : name) (ty : flambda_type),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    simple_of_kind tenv (simple_of_name n) (kind ty) ->
    Flambda2_types.add_equation
      (model_join_scoped_envs join_choices join_depth join_fuel)
      repaired_choices fuel tenv n ty
    = Some tenv' ->
    typing_env_kept tenv tenv'.

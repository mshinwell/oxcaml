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


(* Four steps by which the model's typing environment grows, and for each a
   theorem that the step keeps [typing_env_fits], with the premises of the
   model's own lemmas on the step. README.md explains the term model; the
   proofs are in FlambdaModelFitsKeptProofs.v.
   - [defined_variable_fits_statement]: a variable that is not bound is
     defined ([Typing_env.add_variable_definition]).
   - [replaced_equation_fits_statement]: a name is given a type
     ([Typing_env.replace_equation]).
   - [added_alias_fits_statement]: two simples are made equal
     ([Typing_env.add_alias]).
   - [model_add_equation_kept_statement]: [Flambda2_types.add_equation] adds
     an equation using the meet with [repaired_choices], not the compiler's
     choices [compiler_choices] (types/meet/FlambdaMeet.v). It concludes
     [typing_env_kept] (types/meet/FlambdaMeetKeepsSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage.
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

(* A name is given a type that fits [tenv] ([type_fits]) and has the kind
   of the name. The type is neither obviously unknown nor obviously bottom,
   and it is an alias only if the name is not canonical. *)
Definition replaced_equation_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    simple_of_kind tenv (simple_of_name n) (kind ty) ->
    (* CR-someday mshinwell: this premise and the next two leave out an
       alias type given to a canonical name, and a type that is obviously
       unknown or obviously bottom. *)
    (∀ alias : simple,
       get_alias_opt ty = Some alias ->
       ~ is_canonical (Typing_env.aliases tenv) (simple_of_name n)) ->
    is_obviously_unknown ty = false ->
    is_obviously_bottom ty = false ->
    typing_env_fits (Typing_env.replace_equation tenv n ty).

(* When [Typing_env.add_alias] returns Some (Ok result) for two bound
   canonical elements of the same kind, the new environment satisfies
   [typing_env_fits]. *)
Definition added_alias_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) (kind : flambda_kind),
    typing_env_fits tenv ->
    (* CR-someday mshinwell: these six premises leave out a simple that is
       not canonical or not bound, and two simples of two kinds. *)
    is_canonical (Typing_env.aliases tenv) canonical_element1 ->
    is_canonical (Typing_env.aliases tenv) canonical_element2 ->
    Typing_env.mem_simple None tenv canonical_element1 = true ->
    Typing_env.mem_simple None tenv canonical_element2 = true ->
    simple_of_kind tenv canonical_element1 kind ->
    simple_of_kind tenv canonical_element2 kind ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    typing_env_fits (Typing_env.add_alias_result_t result).

(* The name and the given type have the same kind, and [type_fits tenv ty]
   holds. The meet uses the model's join and [repaired_choices]. *)
Definition model_add_equation_kept_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (fuel : nat) (tenv tenv' : Typing_env.t) (n : name) (ty : flambda_type),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    simple_of_kind tenv (simple_of_name n) (kind ty) ->
    (* CR-someday mshinwell: the meet here uses [repaired_choices]; the
       compiler's choices [compiler_choices] (types/meet/FlambdaMeet.v),
       which differ in the type at [Get_tag], are left out. The model
       states nothing as kept for them (the head of
       FlambdaMeetKeepsSpec.v). *)
    Flambda2_types.add_equation
      (model_join_scoped_envs join_choices join_depth join_fuel)
      repaired_choices fuel tenv n ty
    = Some tenv' ->
    typing_env_kept tenv tenv'.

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

(* Three statements about the model alone, on the typing environment of a
   use of a continuation whose parameters are declared. README.md explains
   the term model.

   In the combined statement, [tenv] stands for the environment at the
   call. [Typing_env.add_definitions_of_params] defines the parameters.
   Then [with_equations] calls [Typing_env.replace_equation] for each
   parameter in order.

   Each statement assumes [typing_env_fits] of its input environment.
   The new environment keeps the input ([typing_env_kept],
   types/meet/FlambdaMeetKeepsSpec.v), and every [Simple] that may occur
   in terms under the input may still occur in terms
   ([simples_in_terms_kept]).
   - [declared_kept_statement]: the parameters are defined.
   - [equation_kept_statement]: one variable is given a type.
   - [use_env_kept_statement]: the two together. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
Import ListNotations.

(* Every [Simple] that may occur in terms under [tenv] may occur in terms
   under [tenv'] ([Typing_env.mem_simple] at the normal name mode). *)
Definition simples_in_terms_kept (tenv tenv' : Typing_env.t) : Prop :=
  ∀ s : simple,
    Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv' s = true.

(* No level before the current one has an equation on [x]. For a variable,
   this is the second alternative of the last premise of the model's
   [replace_equation_invariant_statement]. *)
Definition no_earlier_equation (tenv : Typing_env.t) (x : variable) : Prop :=
  Keyed.lookup name_eqb (Name_var x)
    (flat_map Typing_env_level.equations
       (map Typing_env.One_level.level (Typing_env.prev_levels tenv)))
  = None.

(* [with_equations] takes the variables and types in list order, giving
   each variable its paired type. It stops when either list ends. *)
Fixpoint with_equations (tenv : Typing_env.t) (xs : list variable)
    (tys : list flambda_type) : Typing_env.t :=
  match xs, tys with
  | x :: xs', ty :: tys' =>
    with_equations (Typing_env.replace_equation tenv (Name_var x) ty) xs' tys'
  | _, _ => tenv
  end.

(* The parameters are distinct, and [tenv] binds none of them, as in
   [add_definitions_of_params_invariant_statement]. Each declared parameter
   has its given kind and no equation at an earlier level. *)
Definition declared_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    typing_env_fits tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    let tenv' := Typing_env.add_definitions_of_params tenv params in
    typing_env_kept tenv tenv'
    ∧ simples_in_terms_kept tenv tenv'
    ∧ ∀ (x : variable) (kind : flambda_kind),
        (x, kind) ∈ params ->
        simple_of_kind tenv' (Var x) kind ∧ no_earlier_equation tenv' x.

(* [ty] must not be obviously bottom. An obviously unknown [ty] is allowed
   only if no earlier level has an equation on [x]: the current level drops
   the equation, so an earlier one on [x], if present, would be the latest. *)
Definition equation_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (ty : flambda_type),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    simple_of_kind tenv (Var x) (kind ty) ->
    (∀ alias : simple,
       get_alias_opt ty = Some alias ->
       ~ is_canonical (Typing_env.aliases tenv) (Var x)) ->
    is_obviously_bottom ty = false ->
    is_obviously_unknown ty = false ∨ no_earlier_equation tenv x ->
    let tenv' := Typing_env.replace_equation tenv (Name_var x) ty in
    typing_env_kept tenv tenv'
    ∧ simples_in_terms_kept tenv tenv'
    ∧ ∀ y : variable,
        no_earlier_equation tenv y -> no_earlier_equation tenv' y.

(* A newly declared parameter is canonical, so its type must not be an
   alias. Its type may be obviously unknown: no earlier level has an
   equation on the parameter, and replacing equations preserves this. *)
Definition use_env_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind))
    (tys : list flambda_type),
    typing_env_fits tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    map snd params = map kind tys ->
    Forall
      (fun ty : flambda_type =>
         type_fits tenv ty
         ∧ get_alias_opt ty = None
         ∧ is_obviously_bottom ty = false)
      tys ->
    let tenv' :=
      with_equations (Typing_env.add_definitions_of_params tenv params)
        (map fst params) tys
    in
    typing_env_kept tenv tenv' ∧ simples_in_terms_kept tenv tenv'.

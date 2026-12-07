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


(* This file states which functions of [Typing_env] keep [typing_env_fits].

   [typing_env_fits] (FlambdaMeetSpec.v), what the model asks of a typing
   environment in which a meet is made, has five conditions:
   [typing_env_invariant] (FlambdaTypingEnvInvariantSpec.v);
   [types_well_formed], every type of the environment is well formed;
   [typing_env_kinded] (FlambdaTypingEnvKindedSpec.v), each [Simple] in a
   type is of the kind that the type asks of it, two [Simple]s known to be
   equal have the same kind if both have kinds, and each symbol's type is
   of kind [Value]; [types_equations_kinded], the name of each equation
   inside a type is of the kind of the equation's type; and
   [no_bottom_types], unless the environment is bottom, none of its types
   is obviously bottom. A type of the environment is one that
   [Typing_env.names_to_types] gives for a name. A function keeps a
   condition when, given an environment that has it, it answers one that
   has it. The functions are those of FlambdaTypingEnv.v, which transcribes
   middle_end/flambda2/types/env/typing_env.ml.

   In order: [Typing_env.create] has [typing_env_fits]; [make_bottom]
   answers an environment with [no_bottom_types]; seven functions keep
   [no_bottom_types], [add_definitions_of_params] keeps the conditions on
   well-formedness and kinds, and three functions keep [typing_env_fits],
   each under the premises of its statement; and two environments that
   differ only in their code age relations agree on
   [types_equations_kinded], [no_bottom_types] and [typing_env_fits]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaCodeAgeRelation FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvCodeAgeSpec FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The start                                                                *)
(* ======================================================================== *)

(* [Typing_env.create] has a type for no name, so [no_bottom_types] asks
   nothing of it. *)
Definition create_no_bottom_types_statement : Prop :=
  no_bottom_types Typing_env.create.

Definition create_fits_statement : Prop :=
  typing_env_fits Typing_env.create.

(* ======================================================================== *)
(* No type is obviously bottom, unless the environment is bottom            *)
(* ======================================================================== *)

(* The environment that [make_bottom] answers is bottom, so
   [no_bottom_types] asks nothing of it. *)
Definition make_bottom_no_bottom_types_statement : Prop :=
  ∀ tenv : Typing_env.t, no_bottom_types (Typing_env.make_bottom tenv).

Definition increment_scope_no_bottom_types_statement : Prop :=
  ∀ tenv : Typing_env.t,
    no_bottom_types tenv -> no_bottom_types (Typing_env.increment_scope tenv).

Definition closure_env_no_bottom_types_statement : Prop :=
  ∀ tenv : Typing_env.t,
    no_bottom_types tenv -> no_bottom_types (Typing_env.closure_env tenv).

Definition add_symbol_definition_no_bottom_types_statement : Prop :=
  ∀ (tenv : Typing_env.t) (sym : symbol),
    no_bottom_types tenv ->
    no_bottom_types (Typing_env.add_symbol_definition tenv sym).

(* The variable is given the unknown type of [kind], which is not
   obviously bottom. *)
Definition add_variable_definition_no_bottom_types_statement : Prop :=
  ∀ (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    no_bottom_types tenv ->
    no_bottom_types
      (Typing_env.add_variable_definition tenv var kind name_mode).

Definition add_definitions_of_params_no_bottom_types_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    no_bottom_types tenv ->
    no_bottom_types (Typing_env.add_definitions_of_params tenv params).

(* [replace_equation] gives [ty] to a symbol or to a variable that [tenv]
   binds, and changes no type where [n] is a variable that it does not
   bind. *)
Definition replace_equation_no_bottom_types_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    (* CR-someday mshinwell: [replace_equation_no_bottom_types_statement]
       leaves out an obviously bottom [ty] given in an environment that is
       not bottom. *)
    is_obviously_bottom ty = false ∨ Typing_env.is_bottom tenv = true ->
    no_bottom_types tenv ->
    no_bottom_types (Typing_env.replace_equation tenv n ty).

(* The environment of the result has the types of [tenv], and is bottom
   exactly when [tenv] is. *)
Definition add_alias_no_bottom_types_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    no_bottom_types tenv ->
    no_bottom_types (Typing_env.add_alias_result_t result).

(* ======================================================================== *)
(* The parameters defined                                                   *)
(* ======================================================================== *)

(* Each parameter is given an unknown type, which is well formed. *)
Definition add_definitions_of_params_types_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    types_well_formed tenv ->
    types_well_formed (Typing_env.add_definitions_of_params tenv params).

Definition add_definitions_of_params_kinded_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    typing_env_invariant tenv ->
    (* CR-someday mshinwell: [add_definitions_of_params_kinded_statement] and
       [add_definitions_of_params_equations_kinded_statement] leave out lists
       with a repeated parameter or a parameter that [tenv] binds. *)
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    typing_env_kinded tenv ->
    typing_env_kinded (Typing_env.add_definitions_of_params tenv params).

Definition add_definitions_of_params_equations_kinded_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    types_equations_kinded tenv ->
    types_equations_kinded (Typing_env.add_definitions_of_params tenv params).

(* ======================================================================== *)
(* The code age relation                                                    *)
(* ======================================================================== *)

(* [same_but_code_age_relation] (FlambdaTypingEnvCodeAgeSpec.v): the two
   environments differ at most in their code age relations. *)
Definition same_but_code_age_relation_fits_statement : Prop :=
  ∀ tenv tenv' : Typing_env.t,
    same_but_code_age_relation tenv tenv' ->
    (types_equations_kinded tenv' <-> types_equations_kinded tenv)
    ∧ (no_bottom_types tenv' <-> no_bottom_types tenv)
    ∧ (typing_env_fits tenv' <-> typing_env_fits tenv).

(* ======================================================================== *)
(* The scope of the current level, and names defined                        *)
(* ======================================================================== *)

(* [bump_current_level_scope] makes the scope of the current level the
   next scope. *)
Definition bump_current_level_scope_fits_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv ->
    typing_env_fits (Typing_env.bump_current_level_scope tenv).

Definition add_symbol_definitions_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (syms : list symbol),
    typing_env_fits tenv ->
    typing_env_fits (Typing_env.add_symbol_definitions tenv syms).

Definition add_definition_fits_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (n : name) (name_mode : Name_mode.t)
    (kind : flambda_kind),
    Typing_env.add_definition tenv n name_mode kind = Some tenv' ->
    (* CR-someday mshinwell: [add_definition_fits_statement] leaves out the
       definition of a variable that [tenv] binds. *)
    (∀ var : variable,
      n = Name_var var -> Typing_env.mem None tenv (Name_var var) = false) ->
    typing_env_fits tenv ->
    typing_env_fits tenv'.

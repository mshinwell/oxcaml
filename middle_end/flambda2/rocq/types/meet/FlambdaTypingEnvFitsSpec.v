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


(* When the environment that [Typing_env.create] makes, and the
   environment that a function of [Typing_env] answers, have
   [typing_env_fits] or one of its conditions.

   This file is to be reviewed: the statements. It has no definition.

   FlambdaMeetSpec.typing_env_fits is five conditions on a typing
   environment.
   - The invariant of typing environments
     (FlambdaTypingEnvInvariantSpec.typing_env_invariant).
   - Each type that the environment has for a name is well formed
     ([types_well_formed]).
   - The environment is kinded
     (FlambdaTypingEnvKindedSpec.typing_env_kinded): each [Simple] in a
     type that the environment has for a name is of the kind that the
     type asks of it; two [Simple]s that the environment knows to be
     equal and that are of a kind are of one kind; and a symbol that
     has a type has one of the kind of values.
   - In an equation inside a type that the environment has for a name,
     the name of the equation is of the kind of its type
     ([types_equations_kinded]).
   - Where the environment is not bottom, no type that it has for a
     name is obviously bottom (FlambdaMeetSpec.no_bottom_types).
   The type that the environment has for a name is the one that a
   lookup in [Typing_env.names_to_types] gives. The functions are those
   of FlambdaTypingEnv.v ([Typing_env] of
   middle_end/flambda2/types/env/typing_env.ml).

   What is stated, in this order.
   - [Typing_env.create] has a type for no name, so it has
     [no_bottom_types]. With its invariant, its well-formed types and
     its two conditions on kinds
     (FlambdaTypingEnvInvariantSpec.v, FlambdaTypingEnvKindedSpec.v),
     that gives [typing_env_fits] of it.
   - The environment that [make_bottom] answers has [no_bottom_types],
     with no premise.
   - Where the environment given has [no_bottom_types], so has the
     environment that [increment_scope], [closure_env],
     [add_symbol_definition], [add_variable_definition] or
     [add_definitions_of_params] answers; so has the environment of the
     result of [add_alias], where [add_alias] answers one; and so has
     the environment that [replace_equation] answers, where (the type
     given is not obviously bottom, or the environment given is
     bottom).
   - Where the environment given has [types_well_formed], so has the
     environment that [add_definitions_of_params] answers. Where the
     parameters are different variables and none is bound in the
     environment given: an environment given that has
     [types_equations_kinded] is answered by one that has it; and an
     environment given that has [typing_env_kinded] and the invariant
     is answered by one that has [typing_env_kinded].
   - Where two environments are the same but for their code age
     relations (FlambdaTypingEnvCodeAgeSpec.same_but_code_age_relation),
     for each of [types_equations_kinded], [no_bottom_types] and
     [typing_env_fits], both environments have it or neither has.
   - Where the environment given has [typing_env_fits], so has the
     environment that [bump_current_level_scope] or
     [add_symbol_definitions] answers; and so has the environment that
     [add_definition] answers, where it answers one and the name is a
     symbol or a variable that the environment given does not bind.
   The proofs are in FlambdaTypingEnvFitsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaCodeAgeRelation FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvCodeAgeSpec FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The start                                                                *)
(* ======================================================================== *)

(* The environment that [Typing_env.create] makes has a type for no
   name, so the condition asks nothing of it. *)
Definition create_no_bottom_types_statement : Prop :=
  no_bottom_types Typing_env.create.

Definition create_fits_statement : Prop :=
  typing_env_fits Typing_env.create.

(* ======================================================================== *)
(* No type is obviously bottom, unless the environment is bottom            *)
(* ======================================================================== *)

(* The environment that [make_bottom] answers is bottom, so the
   condition asks nothing of it. The statement has no premise. *)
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

(* Where the environment given has [no_bottom_types], so has the
   environment with the variable defined, whether the variable is
   bound in the environment given or not: the type that the
   environment answered has for the variable is the unknown type of
   the kind given, which is not obviously bottom. *)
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

(* Where the environment given has [no_bottom_types], and the type
   given is not obviously bottom or the environment given is bottom,
   the environment that [replace_equation] answers has
   [no_bottom_types]. The function gives the type to a symbol and to a
   variable that is bound, and changes the type of no name where the
   name is a variable that is not bound. *)
Definition replace_equation_no_bottom_types_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    is_obviously_bottom ty = false ∨ Typing_env.is_bottom tenv = true ->
    no_bottom_types tenv ->
    no_bottom_types (Typing_env.replace_equation tenv n ty).

(* Where the environment given has [no_bottom_types] and [add_alias]
   answers a result, the environment of the result has
   [no_bottom_types]: it has the types of the environment given, and
   is bottom exactly when that one is. *)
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

(* Where the types of the environment given are well formed, so are
   those of the environment with the parameters defined: each
   definition gives its variable an unknown type, which is well
   formed. *)
Definition add_definitions_of_params_types_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    types_well_formed tenv ->
    types_well_formed (Typing_env.add_definitions_of_params tenv params).

(* Where the environment given is kinded and has the invariant, and
   the parameters are different variables of which none is bound in
   it, the environment with the parameters defined is kinded. The
   statement for one variable
   (FlambdaTypingEnvKindedSpec.add_variable_definition_kinded_statement)
   asks the test of well-formedness of the environment before each
   parameter, and the invariant is what the definition of a variable
   keeps. *)
Definition add_definitions_of_params_kinded_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    typing_env_kinded tenv ->
    typing_env_kinded (Typing_env.add_definitions_of_params tenv params).

(* Where the environment given has [types_equations_kinded], and the
   parameters are different variables of which none is bound in it,
   the environment with the parameters defined has
   [types_equations_kinded]. *)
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

(* Where two environments are the same but for their code age
   relations, which may be one relation, for each of
   [types_equations_kinded], [no_bottom_types] and [typing_env_fits],
   both environments have it or neither has. *)
Definition same_but_code_age_relation_fits_statement : Prop :=
  ∀ tenv tenv' : Typing_env.t,
    same_but_code_age_relation tenv tenv' ->
    (types_equations_kinded tenv' <-> types_equations_kinded tenv)
    ∧ (no_bottom_types tenv' <-> no_bottom_types tenv)
    ∧ (typing_env_fits tenv' <-> typing_env_fits tenv).

(* ======================================================================== *)
(* The scope of the current level, and names defined                        *)
(* ======================================================================== *)

(* Where the environment given has [typing_env_fits], so has the
   environment in which the scope of the current level is the next
   scope. *)
Definition bump_current_level_scope_fits_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv ->
    typing_env_fits (Typing_env.bump_current_level_scope tenv).

(* Where the environment given has [typing_env_fits], so has the
   environment with the symbols of any list defined. *)
Definition add_symbol_definitions_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (syms : list symbol),
    typing_env_fits tenv ->
    typing_env_fits (Typing_env.add_symbol_definitions tenv syms).

(* Where the environment given has [typing_env_fits], [add_definition]
   answers [Some tenv'], and the name is a symbol or a variable that
   the environment given does not bind, [tenv'] has
   [typing_env_fits]. *)
Definition add_definition_fits_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (n : name) (name_mode : Name_mode.t)
    (kind : flambda_kind),
    Typing_env.add_definition tenv n name_mode kind = Some tenv' ->
    (∀ var : variable,
      n = Name_var var -> Typing_env.mem None tenv (Name_var var) = false) ->
    typing_env_fits tenv ->
    typing_env_fits tenv'.

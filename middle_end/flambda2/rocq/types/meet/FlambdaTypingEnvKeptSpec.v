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


(* When the environment that a function of [Typing_env] answers keeps
   the environment that the function is given: it has
   [typing_env_fits], and the types that fit, the kinds of [Simple]s
   and the names that are bound are kept.

   This file is to be reviewed: the statements. It has no definition.

   An environment has FlambdaMeetSpec.typing_env_fits where it has the
   invariant of typing environments, its types are well formed, it is
   kinded, the name of each equation inside its types is of the kind
   of its type, and no type that it has for a name is obviously bottom
   unless it is bottom. A type fits an environment
   (FlambdaMeetSpec.type_fits) where it is well formed, its free
   variables are bound in the environment, and its [Simple]s and the
   names of the equations inside it are of the kinds that the type
   asks. FlambdaMeetKeepsSpec.typing_env_kept holds from a first
   environment to a second where the second has [typing_env_fits];
   each type that fits the first fits the second; each [Simple] that
   is of a kind in the first (FlambdaTypingEnvKindedSpec.simple_of_kind)
   is of that same kind in the second; and each name that is bound in
   the first is bound in the second ([Typing_env.mem None]). The
   functions are those of FlambdaTypingEnv.v ([Typing_env] of
   middle_end/flambda2/types/env/typing_env.ml).

   What is stated, in this order.
   - [typing_env_kept] holds from an environment that has
     [typing_env_fits] to itself, and it is transitive.
   - Where the environment given has [typing_env_fits],
     [typing_env_kept] holds from it to the environment that
     [make_bottom], [increment_scope], [bump_current_level_scope],
     [closure_env], [add_symbol_definition] or [add_symbol_definitions]
     answers.
   - Where the environment given has [typing_env_fits] and does not
     bind the variable, [typing_env_kept] holds from it to the
     environment that [add_variable_definition] answers. Where the
     environment given has [typing_env_fits], [add_definition] answers
     an environment, and the name is a symbol or a variable that the
     environment given does not bind, [typing_env_kept] holds from the
     environment given to the one answered.
   - Where the environment given has [typing_env_fits]; the type fits
     it; the name is of the kind of the type; if the type is an alias,
     the name is not canonical; (the type is not obviously bottom, or
     the environment given is bottom); and (the type is not obviously
     unknown, or no level before the current one has an equation on
     the name): [typing_env_kept] holds from the environment given to
     the environment that [replace_equation] answers.
   - A [Simple] that is of a kind in an environment at which the test
     [typing_env_well_formed] answers [true] is bound in it. That test
     is the part of the invariant that has a test; an environment that
     has [typing_env_fits] passes it. Where the environment given has
     [typing_env_fits], the two [Simple]s are canonical and of one
     kind, and [add_alias] answers a result: [typing_env_kept] holds
     from the environment given to the environment of the result.
   - Where the first environment has [typing_env_fits] and the second
     is the first but for its code age relation
     (FlambdaTypingEnvCodeAgeSpec.same_but_code_age_relation),
     [typing_env_kept] holds from the first to the second. So, where
     the environment given has [typing_env_fits], [typing_env_kept]
     holds from it to the environment that [with_code_age_relation] or
     [add_to_code_age_relation] answers.
   The proofs are in FlambdaTypingEnvKeptProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaCodeAgeRelation
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvCodeAgeSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

(* [typing_env_kept] holds from an environment that has
   [typing_env_fits] to itself. *)
Definition typing_env_kept_refl_statement : Prop :=
  ∀ tenv : Typing_env.t, typing_env_fits tenv -> typing_env_kept tenv tenv.

Definition typing_env_kept_trans_statement : Prop :=
  ∀ tenv1 tenv2 tenv3 : Typing_env.t,
    typing_env_kept tenv1 tenv2 ->
    typing_env_kept tenv2 tenv3 ->
    typing_env_kept tenv1 tenv3.

(* ======================================================================== *)
(* The functions that ask only that the environment given fits             *)
(* ======================================================================== *)

(* Where the environment given has [typing_env_fits],
   [typing_env_kept] holds from it to the environment that each of
   these six functions answers. *)
Definition make_bottom_kept_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv -> typing_env_kept tenv (Typing_env.make_bottom tenv).

Definition increment_scope_kept_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv ->
    typing_env_kept tenv (Typing_env.increment_scope tenv).

Definition bump_current_level_scope_kept_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv ->
    typing_env_kept tenv (Typing_env.bump_current_level_scope tenv).

Definition closure_env_kept_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv -> typing_env_kept tenv (Typing_env.closure_env tenv).

Definition add_symbol_definition_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (sym : symbol),
    typing_env_fits tenv ->
    typing_env_kept tenv (Typing_env.add_symbol_definition tenv sym).

Definition add_symbol_definitions_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (syms : list symbol),
    typing_env_fits tenv ->
    typing_env_kept tenv (Typing_env.add_symbol_definitions tenv syms).

(* ======================================================================== *)
(* A definition                                                             *)
(* ======================================================================== *)

(* Where the environment given has [typing_env_fits] and does not bind
   the variable, [typing_env_kept] holds from it to the environment
   with the variable defined. *)
Definition add_variable_definition_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    typing_env_fits tenv ->
    Typing_env.mem None tenv (Name_var var) = false ->
    typing_env_kept tenv
      (Typing_env.add_variable_definition tenv var kind name_mode).

(* Where the environment given has [typing_env_fits], [add_definition]
   answers [Some tenv'], and the name is a symbol or a variable that
   the environment given does not bind, [typing_env_kept] holds from
   the environment given to [tenv']. *)
Definition add_definition_kept_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (n : name) (name_mode : Name_mode.t)
    (kind : flambda_kind),
    typing_env_fits tenv ->
    Typing_env.add_definition tenv n name_mode kind = Some tenv' ->
    (∀ var : variable,
      n = Name_var var -> Typing_env.mem None tenv (Name_var var) = false) ->
    typing_env_kept tenv tenv'.

(* ======================================================================== *)
(* An equation and an alias                                                 *)
(* ======================================================================== *)

(* Where the environment given has [typing_env_fits]; the type fits
   it; the name is of the kind of the type; if the type is an alias,
   the name is not canonical; the type is not obviously bottom, or the
   environment given is bottom; and the type is not obviously unknown,
   or no level before the current one has an equation on the name:
   [typing_env_kept] holds from the environment given to the
   environment that [replace_equation] answers. *)
Definition replace_equation_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    simple_of_kind tenv (simple_of_name n) (kind ty) ->
    (∀ alias : simple,
      get_alias_opt ty = Some alias ->
      ~ is_canonical (Typing_env.aliases tenv) (simple_of_name n)) ->
    is_obviously_bottom ty = false ∨ Typing_env.is_bottom tenv = true ->
    is_obviously_unknown ty = false
    ∨ Keyed.lookup name_eqb n
        (flat_map Typing_env_level.equations
           (map Typing_env.One_level.level (Typing_env.prev_levels tenv)))
      = None ->
    typing_env_kept tenv (Typing_env.replace_equation tenv n ty).

(* A [Simple] that is of a kind in an environment at which the test
   [typing_env_well_formed] answers [true] is bound in it: a constant
   always; a variable because it has a type; a symbol because it is
   defined, or has a type and the test asks that a symbol with a type
   is defined. The invariant is that test and [levels_agree], which
   this statement does not ask. *)
Definition simple_of_kind_bound_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s : simple) (kind : flambda_kind),
    typing_env_well_formed tenv = true ->
    simple_of_kind tenv s kind ->
    Typing_env.mem_simple None tenv s = true.

(* Where the environment given has [typing_env_fits], the two
   [Simple]s are canonical in it and of one kind, and [add_alias]
   answers [Some (Ok result)], [typing_env_kept] holds from the
   environment given to the environment of [result]. The two
   [Simple]s are bound in the environment given, by
   [simple_of_kind_bound_statement]. *)
Definition add_alias_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) (kind : flambda_kind),
    typing_env_fits tenv ->
    is_canonical (Typing_env.aliases tenv) canonical_element1 ->
    is_canonical (Typing_env.aliases tenv) canonical_element2 ->
    simple_of_kind tenv canonical_element1 kind ->
    simple_of_kind tenv canonical_element2 kind ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    typing_env_kept tenv (Typing_env.add_alias_result_t result).

(* ======================================================================== *)
(* The code age relation                                                    *)
(* ======================================================================== *)

(* Where the first environment has [typing_env_fits] and the second is
   the first but for its code age relation, [typing_env_kept] holds
   from the first to the second. *)
Definition same_but_code_age_relation_kept_statement : Prop :=
  ∀ tenv tenv' : Typing_env.t,
    typing_env_fits tenv ->
    same_but_code_age_relation tenv tenv' ->
    typing_env_kept tenv tenv'.

(* Where the environment given has [typing_env_fits],
   [typing_env_kept] holds from it to the environment with another
   code age relation, and to the environment that
   [add_to_code_age_relation] answers: one code id is made a newer
   version of another, or, where no older code id is given, the
   environment is the one given. *)
Definition with_code_age_relation_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (rel : Code_age_relation.t),
    typing_env_fits tenv ->
    typing_env_kept tenv (Typing_env.with_code_age_relation tenv rel).

Definition add_to_code_age_relation_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id),
    typing_env_fits tenv ->
    typing_env_kept tenv
      (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id).

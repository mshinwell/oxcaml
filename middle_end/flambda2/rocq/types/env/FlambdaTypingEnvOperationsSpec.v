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


(* When changing a typing environment preserves its satisfaction.

   This file is to be reviewed: the statements. The functions are those
   of FlambdaTypingEnv.v ([Typing_env] of
   middle_end/flambda2/types/env/typing_env.ml). Satisfaction is defined
   in FlambdaTypingEnvSpec.v. The README.md of middle_end/flambda2/rocq/
   explains the terms valuation and satisfies.

   The statements about [typing_env_satisfied_but] fix the exempt names
   before and after the operation. The value of an exempt name need only
   have the kind of its type; aliases must still have the same value or
   both lack a value. Taking no names exempt gives strict satisfaction.
   This does not in general give [typing_env_satisfied], whose exempt
   names depend on the environment. An environment mentions a variable
   ([typing_env_mentions]) when it has a type for it, or names it in a
   type or in its aliases.

   [increment_scope], [closure_env] and [add_symbol_definition] do not
   change which valuations satisfy the environment. Defining variables
   keeps satisfaction when their values are of their kinds.
   [replace_equation] keeps it when the value of the name has the new
   type, and [add_alias] when the two elements have the same value.
   Other statements say what these two functions leave as it is, for the
   statements about [Meet_env]. Last, binding in the machine a variable
   that the environment does not bind, and the static environment
   growing, keep satisfaction.

   The proofs are in FlambdaTypingEnvOperationsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec.
Import ListNotations.

(* ======================================================================== *)
(* Scopes and symbols                                                       *)
(* ======================================================================== *)

Definition increment_scope_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t),
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.increment_scope tenv)
    <-> typing_env_satisfied_but exempt statics valuation tenv.

Definition closure_env_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t),
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.closure_env tenv)
    <-> typing_env_satisfied_but exempt statics valuation tenv.

Definition add_symbol_definition_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (sym : symbol),
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.add_symbol_definition tenv sym)
    <-> typing_env_satisfied_but exempt statics valuation tenv.

(* [increment_scope] keeps [env_satisfies_strictly] both ways: the machine
   binds the variables in scope in terms, and some valuation that strictly
   satisfies the typing environment gives them the machine's values. *)
Definition increment_scope_env_satisfies_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    env_satisfies_strictly (Typing_env.increment_scope tenv) statics vars
    <-> env_satisfies_strictly tenv statics vars.

(* ======================================================================== *)
(* Defining a variable                                                      *)
(* ======================================================================== *)

(* The valuation is unchanged. The theorem assumes that its value for the
   variable, if it has one, is of the kind [kind]. *)
Definition add_variable_definition_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    typing_env_satisfied_but exempt statics valuation tenv ->
    (∀ v : value, lookup var valuation = Some v -> kind_of_value v = kind) ->
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.add_variable_definition tenv var kind name_mode).

(* The valuation binds the variable to any value of the kind, poison
   included. The theorem assumes that the environment does not mention
   the variable. *)
Definition add_variable_definition_satisfied_bind_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t) (v : value),
    typing_env_satisfied_but exempt statics valuation tenv ->
    ~ typing_env_mentions tenv var ->
    kind_of_value v = kind ->
    typing_env_satisfied_but exempt statics ((var, v) :: valuation)
      (Typing_env.add_variable_definition tenv var kind name_mode).

(* An environment that is well formed does not mention a variable that
   it does not bind. *)
Definition well_formed_not_mentioned_statement : Prop :=
  ∀ (tenv : Typing_env.t) (var : variable),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var var) = false ->
    ~ typing_env_mentions tenv var.

(* Conversely, if the environment does not bind the variable, a valuation
   that satisfies it with the variable defined satisfies it before. *)
Definition add_variable_definition_satisfied_inv_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    Typing_env.mem None tenv (Name_var var) = false ->
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.add_variable_definition tenv var kind name_mode) ->
    typing_env_satisfied_but exempt statics valuation tenv.

(* After [add_variable_definition], the environment mentions only the new
   variable and the variables that it mentioned before. *)
Definition add_variable_definition_mentions_statement : Prop :=
  ∀ (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t) (x : variable),
    typing_env_mentions
      (Typing_env.add_variable_definition tenv var kind name_mode) x ->
    x = var ∨ typing_env_mentions tenv x.

(* The valuation binds the parameters as a call or a jump does
   ([bind_params]), each to a value of its kind. The theorem assumes that
   they are distinct and that the environment mentions none of them. *)
Definition add_definitions_of_params_satisfied_bind_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env)
    (valuation valuation' : env) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) (vs : list value),
    typing_env_satisfied_but exempt statics valuation tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable, x ∈ map fst params -> ~ typing_env_mentions tenv x) ->
    Forall2 (fun param v => kind_of_value v = snd param) params vs ->
    bind_params (map fst params) vs valuation = Some valuation' ->
    typing_env_satisfied_but exempt statics valuation'
      (Typing_env.add_definitions_of_params tenv params).

(* ======================================================================== *)
(* A new type for a name                                                    *)
(* ======================================================================== *)

(* The theorem assumes that the value of the name, if it has one, has the
   new type, unless the name is exempt. *)
Definition replace_equation_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    typing_env_satisfied_but exempt statics valuation tenv ->
    (∀ v : value,
      value_of_name valuation n = Some v ->
      has_type_unless (exempt n) statics valuation v ty) ->
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.replace_equation tenv n ty).

(* [Typing_env.replace_equation] changes nothing but the type of the name
   and the equations of the current level. *)
Definition replace_equation_frame_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    let tenv' := Typing_env.replace_equation tenv n ty in
    Typing_env.defined_symbols tenv' = Typing_env.defined_symbols tenv
    ∧ Typing_env.prev_levels tenv' = Typing_env.prev_levels tenv
    ∧ Typing_env.current_scope tenv' = Typing_env.current_scope tenv
    ∧ Typing_env_level.defined_vars
        (Typing_env.One_level.level (Typing_env.current_level tenv'))
      = Typing_env_level.defined_vars
          (Typing_env.One_level.level (Typing_env.current_level tenv))
    ∧ Typing_env_level.binding_times
        (Typing_env.One_level.level (Typing_env.current_level tenv'))
      = Typing_env_level.binding_times
          (Typing_env.One_level.level (Typing_env.current_level tenv))
    ∧ Typing_env.next_binding_time tenv' = Typing_env.next_binding_time tenv
    ∧ Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv
    ∧ Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv
    ∧ Typing_env.aliases tenv' = Typing_env.aliases tenv.

(* Every equation of the current level afterwards is the new equation of
   the name or an equation of the current level before. *)
Definition replace_equation_equations_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n m : name) (ty ty' : flambda_type),
    (m, ty')
    ∈ Typing_env_level.equations
        (Typing_env.One_level.level
           (Typing_env.current_level (Typing_env.replace_equation tenv n ty)))
    ->
    (m = n ∧ ty' = ty)
    ∨ (m, ty')
      ∈ Typing_env_level.equations
          (Typing_env.One_level.level (Typing_env.current_level tenv)).

(* The type of every other name, with its binding time and its name mode,
   does not change. *)
Definition replace_equation_lookup_other_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n m : name) (ty : flambda_type),
    m <> n ->
    Keyed.lookup name_eqb m
      (Typing_env.names_to_types (Typing_env.replace_equation tenv n ty))
    = Keyed.lookup name_eqb m (Typing_env.names_to_types tenv).

(* A variable that has a type gets the new one, with the same binding
   time and name mode; one that has none still has none. A symbol gets
   the new type, with the binding time and name mode of symbols. *)
Definition replace_equation_lookup_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    Keyed.lookup name_eqb n
      (Typing_env.names_to_types (Typing_env.replace_equation tenv n ty))
    = match n with
      | Name_var _ =>
        option_map (fun entry => (ty, snd entry))
          (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
      | Name_symbol _ => Some (ty, Binding_time.With_name_mode.symbols)
      end.

(* If the name has a value and had a type before, the converse asks that
   the value has the old type, or just its kind if the name is exempt.
   [Typing_env.replace_equation] does not compare the types. *)
Definition replace_equation_satisfied_inv_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    (∀ (ty' : flambda_type)
       (binding_time_and_mode : Binding_time.With_name_mode.t) (v : value),
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty', binding_time_and_mode) ->
      value_of_name valuation n = Some v ->
      has_type_unless (exempt n) statics valuation v ty') ->
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.replace_equation tenv n ty) ->
    typing_env_satisfied_but exempt statics valuation tenv.

(* ======================================================================== *)
(* Making two canonical elements aliases                                    *)
(* ======================================================================== *)

(* A canonical element is the representative of a class of aliases. The
   theorem assumes that the valuation gives the two the same value, or
   gives neither a value. *)
Definition add_alias_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    typing_env_satisfied_but exempt statics valuation tenv ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    eval_simple valuation canonical_element1
    = eval_simple valuation canonical_element2 ->
    typing_env_satisfied_but exempt statics valuation
      (Typing_env.add_alias_result_t result).

(* [Typing_env.add_alias] changes only the aliases, which become those
   that [Aliases.add] answers; the canonical element and the demoted name
   are those of [Aliases.add]. *)
Definition add_alias_frame_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    let tenv' := Typing_env.add_alias_result_t result in
    (∃ added : Aliases.add_result,
      Aliases.add (Typing_env.binding_time_resolver tenv)
        (Typing_env.names_to_types tenv) (Typing_env.aliases tenv)
        canonical_element1 canonical_element2
      = Some (Or_bottom.Ok added)
      ∧ Typing_env.aliases tenv' = Aliases.add_result_t added
      ∧ Typing_env.canonical_element result
        = Aliases.canonical_element added
      ∧ Typing_env.demoted_name result = Aliases.demoted_name added)
    ∧ Typing_env.defined_symbols tenv' = Typing_env.defined_symbols tenv
    ∧ Typing_env.prev_levels tenv' = Typing_env.prev_levels tenv
    ∧ Typing_env.current_level tenv' = Typing_env.current_level tenv
    ∧ Typing_env.names_to_types tenv' = Typing_env.names_to_types tenv
    ∧ Typing_env.next_binding_time tenv' = Typing_env.next_binding_time tenv
    ∧ Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv
    ∧ Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv.

(* Where the answer is bottom, the two are different constants, and no
   valuation gives them the same value. *)
Definition add_alias_bottom_statement : Prop :=
  ∀ (valuation : env) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some Bottom ->
    eval_simple valuation canonical_element1
    <> eval_simple valuation canonical_element2.

(* ======================================================================== *)
(* The machine and the static environment                                   *)
(* ======================================================================== *)

(* Satisfaction is kept when the static environment grows, as it does
   while a program runs. *)
Definition satisfied_but_statics_extend_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics statics' : static_env)
    (valuation : env) (tenv : Typing_env.t),
    statics_extend statics statics' ->
    typing_env_satisfied_but exempt statics valuation tenv ->
    typing_env_satisfied_but exempt statics' valuation tenv.

Definition env_satisfies_strictly_statics_extend_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics statics' : static_env) (vars : env),
    statics_extend statics statics' ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly tenv statics' vars.

(* The machine binds a variable that the typing environment does not
   bind, such as a variable of the term that the environment has not
   been told of or has no use for. *)
Definition env_satisfies_strictly_bind_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (x : variable) (v : value),
    Typing_env.mem None tenv (Name_var x) = false ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly tenv statics ((x, v) :: vars).

Definition env_satisfies_bind_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (x : variable) (v : value),
    Typing_env.mem None tenv (Name_var x) = false ->
    env_satisfies tenv statics vars ->
    env_satisfies tenv statics ((x, v) :: vars).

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


(* What satisfies a typing environment, and what looking up a name gives.

   This file is to be reviewed: [typing_env_satisfied_but], the notions
   made with it ([typing_env_satisfied_strictly] and
   [typing_env_satisfied]; [env_satisfies_strictly] and [env_satisfies]
   for the machine), what they are made of, and the statements.

   The environment is FlambdaTypingEnv.v, to be read against
   middle_end/flambda2/types/env/typing_env.ml. The compiler has no
   definition of satisfaction: these are to be read against what its
   users take an environment to mean. Those are [Typing_env.find] and
   [type_simple_in_term_exn] as Simplify calls them
   (simplify/simplify_simple.ml), [Expand_head.expand_head] and the
   provers; how Simplify extends the environment under binders
   (simplify/env/downwards_env.ml: [define_variable], [add_variable],
   [add_parameters], [enter_set_of_closures]); and how it makes the
   environment of a handler from those of its uses
   (simplify/join_points.ml, types/join_levels_old.ml and
   types/env/join_env.ml).

   The README.md of middle_end/flambda2/rocq/ explains the terms
   valuation and satisfies. A valuation may give a value to a variable
   that has none where the term runs, such as one that a join makes
   existential, which some uses of the continuation do not bind, or one
   that is out of scope in the body of a function
   ([Typing_env.closure_env]). The machine satisfies an environment
   ([env_satisfies]) when it binds the variables in scope and agrees on
   them with a valuation that satisfies the environment. The proofs are
   in FlambdaTypingEnvProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv.
Import ListNotations.

(* ======================================================================== *)
(* What satisfies a typing environment                                      *)
(* ======================================================================== *)

(* The value [v] of a name whose type is [ty] has that type, or the name
   is exempt and [v] has the kind of [ty]. *)
Definition has_type_unless (exempt : Prop) (statics : static_env)
    (valuation : env) (v : value) (ty : flambda_type) : Prop :=
  (exempt ∧ kind_of_value v = kind ty)
  ∨ type_satisfied statics valuation v ty.

(* Every name that has a type in [names_to_types] and a value in the
   valuation has a value of that type, unless the name is exempt. *)
Definition names_have_their_types_but (exempt : name -> Prop)
    (statics : static_env) (valuation : env) (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t) (v : value),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    value_of_name valuation n = Some v ->
    has_type_unless (exempt n) statics valuation v ty.

(* A valuation satisfies a typing environment, with the names [exempt]
   exempt: the environment is not bottom, its names have their types,
   and aliases have the same value or neither has a value. *)
(* CR-someday mshinwell: Lifting. Where Simplify lifts the block or the
   closure that a variable is bound to, it gives the variable the type "is
   this symbol" at a place where the term before has bound no such symbol;
   only the term that Simplify produces binds it, earlier. The values of a
   run of the term before do not satisfy that environment. *)
Definition typing_env_satisfied_but (exempt : name -> Prop)
    (statics : static_env) (valuation : env) (tenv : Typing_env.t) : Prop :=
  Typing_env.is_bottom tenv = false
  ∧ names_have_their_types_but exempt statics valuation tenv
  ∧ aliases_respected (Typing_env.aliases tenv) valuation.

(* A valuation satisfies a typing environment strictly when no name is
   exempt. The statements about types (meet, join, the provers) take this
   one: with an exempt name, a value of the alias type of the name need
   not have the type found for it ([alias_has_type_found_statement]). *)
(* CR-someday mshinwell: Unboxing of variants passes poison for the
   parameters of the fields of an inactive case, which keep their types on
   every path. Where such a type does not admit poison, the valuation does
   not satisfy the environment strictly, and the statements that require
   strict satisfaction do not cover that run. *)
Definition typing_env_satisfied_strictly (statics : static_env)
    (valuation : env) (tenv : Typing_env.t) : Prop :=
  typing_env_satisfied_but (fun _ => False) statics valuation tenv.

(* A name holds poison in a valuation. A valuation that satisfies an
   environment strictly may give poison to a name whose type admits it:
   the unknown type, an alias of a name that holds poison, or the type of
   the values that are not null. *)
Definition holds_poison (valuation : env) (n : name) : Prop :=
  ∃ v : value, value_of_name valuation n = Some v ∧ is_poison v.

(* A type is, at its head, an [Is_int] or a [Get_tag] relation on a name
   that holds poison. Unboxing gives this type to the [Is_int] or tag
   parameter of a field of an inactive case of a variant; that parameter
   holds 0. [Is_null] is left out: it relates poison of kind value to 0. *)
Definition relation_on_poison (valuation : env) (ty : flambda_type) : Prop :=
  ∃ (head : head_of_kind_naked_immediate) (relation : Relation.t)
    (scrutinee : name),
    ty = Type_naked_immediate (Ok (No_alias head))
    ∧ (relation, scrutinee) ∈ inverse_relations head
    ∧ (relation = Relation.Is_int ∨ relation = Relation.Get_tag)
    ∧ holds_poison valuation scrutinee.

(* A name is exempt where poison is when it holds poison or its type is a
   [relation_on_poison]. *)
Definition exempt_by_poison (valuation : env) (tenv : Typing_env.t)
    (n : name) : Prop :=
  holds_poison valuation n
  ∨ ∃ (ty : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty, binding_time_and_mode)
      ∧ relation_on_poison valuation ty.

(* A valuation satisfies a typing environment when it does with the names
   of [exempt_by_poison] exempt (decision D26). *)
(* CR mshinwell: nothing is asked of the type of a name whose value is
   poison. That is a decision of the model, which the compiler does not
   state. Unboxing gives the parameters that stand for the fields of an
   inactive case of a variant their types on every path, and passes
   poison for them (simplify/unboxing/unboxing_epa.ml,
   build_unboxing_denv.ml). It relies on there being no strict use of
   such a parameter where it holds poison, and no meet of its type to
   bottom there; nothing checks either. The same of the [Is_int] and
   tag parameters of such a field that is unboxed in turn, for which
   unboxing passes 0. Decision D26. *)
(* CR mshinwell: a valuation may give poison to a variable that exists
   only in types, of which nothing is then asked: the exemption of
   poison is by the value, for every name, and not only for the names
   that a term binds. The alternative is to exempt only the variables
   in scope, those that a closure has captured and those that a join
   has made existential from a variable of a use; the environment does
   not record the last two. Nothing is known to go wrong with the
   choice made. Decision D26. *)
Definition typing_env_satisfied (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) : Prop :=
  typing_env_satisfied_but (exempt_by_poison valuation tenv) statics
    valuation tenv.

(* A variable may occur in a term simplified under the typing environment:
   it is bound with the normal name mode and is not out of scope. This is
   the compiler's [Typing_env.mem ~min_name_mode:Name_mode.normal]. *)
Definition in_scope_in_terms (tenv : Typing_env.t) (x : variable) : Prop :=
  Typing_env.mem (Some Name_mode.normal) tenv (Name_var x) = true.

(* The machine binds the variables that may occur in terms. *)
Definition bound_in_terms (tenv : Typing_env.t) (vars : env) : Prop :=
  ∀ x : variable,
    in_scope_in_terms tenv x -> ∃ v : value, lookup x vars = Some v.

(* A valuation gives the variables that may occur in terms the values
   that the machine has for them. *)
Definition agrees_in_terms (tenv : Typing_env.t) (valuation vars : env)
    : Prop :=
  ∀ x : variable,
    in_scope_in_terms tenv x -> lookup x valuation = lookup x vars.

(* The static environment and the variables of a state of the machine
   satisfy a typing environment: the machine binds the variables in scope,
   and some valuation that satisfies the environment gives them the values
   that the machine has for them. The other variables of the typing
   environment have the values that the valuation chooses, or none. *)
Definition env_satisfies (tenv : Typing_env.t) (statics : static_env)
    (vars : env) : Prop :=
  bound_in_terms tenv vars
  ∧ ∃ valuation : env,
      typing_env_satisfied statics valuation tenv
      ∧ agrees_in_terms tenv valuation vars.

(* The same with no name exempt. *)
Definition env_satisfies_strictly (tenv : Typing_env.t)
    (statics : static_env) (vars : env) : Prop :=
  bound_in_terms tenv vars
  ∧ ∃ valuation : env,
      typing_env_satisfied_strictly statics valuation tenv
      ∧ agrees_in_terms tenv valuation vars.

(* [has_type_unless] gives the kind of the value, exempt or not, and the
   type when the name is not exempt. *)
Definition has_type_unless_kind_statement : Prop :=
  ∀ (exempt : Prop) (statics : static_env) (valuation : env) (v : value)
    (ty : flambda_type),
    has_type_unless exempt statics valuation v ty ->
    kind_of_value v = kind ty.

Definition has_type_unless_not_exempt_statement : Prop :=
  ∀ (exempt : Prop) (statics : static_env) (valuation : env) (v : value)
    (ty : flambda_type),
    has_type_unless exempt statics valuation v ty ->
    ~ exempt ->
    type_satisfied statics valuation v ty.

(* ======================================================================== *)
(* How the notions compare                                                  *)
(* ======================================================================== *)

(* The more names are exempt, the less is asked. *)
Definition satisfied_but_weaken_statement : Prop :=
  ∀ (exempt exempt' : name -> Prop) (statics : static_env)
    (valuation : env) (tenv : Typing_env.t),
    (∀ n : name, exempt n -> exempt' n) ->
    typing_env_satisfied_but exempt statics valuation tenv ->
    typing_env_satisfied_but exempt' statics valuation tenv.

(* A valuation that satisfies an environment strictly satisfies it. *)
Definition satisfied_strictly_satisfied_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t),
    typing_env_satisfied_strictly statics valuation tenv ->
    typing_env_satisfied statics valuation tenv.

(* A valuation in which no name holds poison and that satisfies an
   environment satisfies it strictly. *)
Definition satisfied_no_poison_strictly_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t),
    (∀ n : name, ~ holds_poison valuation n) ->
    typing_env_satisfied statics valuation tenv ->
    typing_env_satisfied_strictly statics valuation tenv.

Definition env_satisfies_strictly_env_satisfies_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    env_satisfies_strictly tenv statics vars ->
    env_satisfies tenv statics vars.

(* ======================================================================== *)
(* What satisfaction depends on                                             *)
(* ======================================================================== *)

(* A typing environment mentions a variable when it has a type for it, a
   type that it has for a name mentions it, or its aliases mention it. *)
Definition typing_env_mentions (tenv : Typing_env.t) (x : variable) : Prop :=
  (∃ (ty : flambda_type)
     (binding_time_and_mode : Binding_time.With_name_mode.t),
     Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
     = Some (ty, binding_time_and_mode))
  ∨ (∃ (n : name) (ty : flambda_type)
       (binding_time_and_mode : Binding_time.With_name_mode.t),
       Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
       = Some (ty, binding_time_and_mode)
       ∧ x ∈ free_variables ty)
  ∨ aliases_mention (Typing_env.aliases tenv) (Name_var x).

(* Whether a valuation satisfies an environment depends only on the values
   of the variables that the environment mentions. *)
Definition satisfied_but_coincide_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env)
    (valuation valuation' : env) (tenv : Typing_env.t),
    (∀ x : variable,
      typing_env_mentions tenv x ->
      lookup x valuation = lookup x valuation') ->
    typing_env_satisfied_but exempt statics valuation tenv ->
    typing_env_satisfied_but exempt statics valuation' tenv.

Definition typing_env_satisfied_coincide_statement : Prop :=
  ∀ (statics : static_env) (valuation valuation' : env)
    (tenv : Typing_env.t),
    (∀ x : variable,
      typing_env_mentions tenv x ->
      lookup x valuation = lookup x valuation') ->
    typing_env_satisfied statics valuation tenv ->
    typing_env_satisfied statics valuation' tenv.

(* Whether the machine satisfies an environment depends only on the
   values of the variables in scope. *)
Definition env_satisfies_coincide_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars vars' : env),
    (∀ x : variable,
      in_scope_in_terms tenv x -> lookup x vars = lookup x vars') ->
    env_satisfies tenv statics vars ->
    env_satisfies tenv statics vars'.

Definition env_satisfies_strictly_coincide_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars vars' : env),
    (∀ x : variable,
      in_scope_in_terms tenv x -> lookup x vars = lookup x vars') ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly tenv statics vars'.

(* If the machine binds the variables in scope and its variables, taken as
   a valuation, satisfy the environment, then the machine satisfies it. *)
Definition satisfied_strictly_env_satisfies_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    bound_in_terms tenv vars ->
    typing_env_satisfied_strictly statics vars tenv ->
    env_satisfies_strictly tenv statics vars.

Definition typing_env_satisfied_env_satisfies_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    bound_in_terms tenv vars ->
    typing_env_satisfied statics vars tenv ->
    env_satisfies tenv statics vars.

(* ======================================================================== *)
(* What every environment satisfies, and what none does                     *)
(* ======================================================================== *)

(* [Typing_env.create], which knows nothing, is strictly satisfied by
   every static environment and environment of variables. *)
Definition create_satisfied_statement : Prop :=
  ∀ (statics : static_env) (vars : env),
    env_satisfies_strictly Typing_env.create statics vars.

(* No valuation satisfies a bottom environment, whatever names are exempt. *)
Definition bottom_not_satisfied_but_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t),
    Typing_env.is_bottom tenv = true ->
    ~ typing_env_satisfied_but exempt statics valuation tenv.

Definition bottom_not_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    Typing_env.is_bottom tenv = true -> ~ env_satisfies tenv statics vars.

Definition make_bottom_not_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    ~ env_satisfies (Typing_env.make_bottom tenv) statics vars.

(* ======================================================================== *)
(* Looking a name up                                                        *)
(* ======================================================================== *)

(* Under a valuation that satisfies the environment, a name that has a
   value has the type that [find] gives it, unless the name is exempt. *)
Definition find_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (n : name) (kind : option flambda_kind)
    (ty : flambda_type) (v : value),
    typing_env_satisfied_but exempt statics valuation tenv ->
    Typing_env.find tenv n kind = Some ty ->
    value_of_name valuation n = Some v ->
    has_type_unless (exempt n) statics valuation v ty.

(* Strictly: the value of a name has the type found for it. *)
Definition find_satisfied_strictly_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (n : name) (kind : option flambda_kind) (ty : flambda_type) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    Typing_env.find tenv n kind = Some ty ->
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty.

(* So, strictly, a value of the alias type of a name has the type found
   for the name: an alias may be replaced by the type found for the name
   that it is an alias of. *)
Definition alias_has_type_found_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (n : name) (kind : option flambda_kind) (ty : flambda_type)
    (k : flambda_kind) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    Typing_env.find tenv n kind = Some ty ->
    type_satisfied statics valuation v (alias_type_of k (simple_of_name n)) ->
    type_satisfied statics valuation v ty.

(* Under [typing_env_satisfied], a name whose value is not poison has the
   type found for it, unless that type is a [relation_on_poison]. *)
Definition find_not_poison_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (n : name) (kind : option flambda_kind) (ty : flambda_type) (v : value),
    typing_env_satisfied statics valuation tenv ->
    Typing_env.find tenv n kind = Some ty ->
    value_of_name valuation n = Some v ->
    ~ is_poison v ->
    ~ relation_on_poison valuation ty ->
    type_satisfied statics valuation v ty.

(* The type found is of the kind asked for. *)
Definition find_kind_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (kind : flambda_kind)
    (ty : flambda_type),
    Typing_env.find tenv n (Some kind) = Some ty ->
    FlambdaTypeGrammar.kind ty = kind.

(* What is found, whether the environment is bottom or not: the type
   that the environment has for the name; a bottom type, in an
   environment that is bottom; or, for a symbol that is defined and has
   no type, the type of the values that are not null. *)
Definition find_cases_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (kind : option flambda_kind)
    (ty : flambda_type),
    Typing_env.find tenv n kind = Some ty ->
    (∃ binding_time_and_mode : Binding_time.With_name_mode.t,
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty, binding_time_and_mode))
    ∨ (∃ k : flambda_kind, ty = bottom k)
    ∨ ty = any_non_null_value.

(* A name of which [mem] answers true has a type. *)
Definition mem_find_statement : Prop :=
  ∀ (tenv : Typing_env.t) (min_name_mode : option Name_mode.t) (n : name),
    Typing_env.mem min_name_mode tenv n = true ->
    ∃ ty : flambda_type, Typing_env.find tenv n None = Some ty.

(* If the machine satisfies the environment, it binds each variable in
   scope to a value of the kind of the type found for that variable. *)
Definition in_scope_in_terms_bound_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (x : variable) (ty : flambda_type),
    env_satisfies tenv statics vars ->
    in_scope_in_terms tenv x ->
    Typing_env.find tenv (Name_var x) None = Some ty ->
    ∃ v : value,
      lookup x vars = Some v
      ∧ kind_of_value v = FlambdaTypeGrammar.kind ty.

(* The type found for a variable in scope, if it mentions only variables
   in scope, is the type of the value that the machine has for it:
   strictly, and under [env_satisfies] unless that value is poison or the
   type is a [relation_on_poison]. *)
Definition find_variable_in_terms_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (x : variable) (kind : option flambda_kind) (ty : flambda_type)
    (v : value),
    env_satisfies_strictly tenv statics vars ->
    in_scope_in_terms tenv x ->
    Typing_env.find tenv (Name_var x) kind = Some ty ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    lookup x vars = Some v ->
    type_satisfied statics vars v ty.

Definition find_variable_in_terms_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (x : variable) (kind : option flambda_kind) (ty : flambda_type)
    (v : value),
    env_satisfies tenv statics vars ->
    in_scope_in_terms tenv x ->
    Typing_env.find tenv (Name_var x) kind = Some ty ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    lookup x vars = Some v ->
    ~ is_poison v ->
    ~ relation_on_poison vars ty ->
    type_satisfied statics vars v ty.

(* If the machine satisfies the environment and the type found for a
   symbol mentions only variables in scope, the symbol, as a value, has
   that type. *)
Definition find_symbol_in_terms_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (s : symbol)
    (kind : option flambda_kind) (ty : flambda_type),
    env_satisfies tenv statics vars ->
    Typing_env.find tenv (Name_symbol s) kind = Some ty ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    type_satisfied statics vars (Value_symbol s) ty.

(* ======================================================================== *)
(* Canonical elements                                                       *)
(* ======================================================================== *)

(* The statements about valuations below hold for any choice of exempt
   names. *)

(* The canonical element of a [Simple] has the value of the [Simple],
   or neither has a value. *)
Definition canonical_ignoring_name_mode_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (s : simple),
    typing_env_satisfied_but exempt statics valuation tenv ->
    eval_simple valuation
      (Typing_env.get_canonical_simple_ignoring_name_mode tenv s)
    = eval_simple valuation s.

Definition get_canonical_simple_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t)
    (min_name_mode name_mode_of_existing_simple : option Name_mode.t)
    (s canonical : simple),
    typing_env_satisfied_but exempt statics valuation tenv ->
    Typing_env.get_canonical_simple_exn tenv min_name_mode
      name_mode_of_existing_simple s
    = Some (Some canonical) ->
    eval_simple valuation canonical = eval_simple valuation s.

(* If a type is an alias whose canonical element is found, a value of the
   type is the value of that element. *)
Definition get_alias_then_canonical_simple_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t)
    (min_name_mode name_mode_of_existing_simple : option Name_mode.t)
    (typ : flambda_type) (canonical : simple) (v : value),
    typing_env_satisfied_but exempt statics valuation tenv ->
    Typing_env.get_alias_then_canonical_simple_exn tenv min_name_mode
      name_mode_of_existing_simple typ
    = Some (Some canonical) ->
    type_satisfied statics valuation v typ ->
    eval_simple valuation canonical = Some v.

(* The type of a [Simple] that occurs in a term: the canonical element
   answered has the value of the [Simple], and that value, if there is
   one, has the type answered. *)
Definition type_simple_in_term_satisfied_statement : Prop :=
  ∀ (exempt : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (min_name_mode : option Name_mode.t)
    (s canonical : simple) (ty : flambda_type),
    typing_env_satisfied_but exempt statics valuation tenv ->
    Typing_env.type_simple_in_term_exn tenv min_name_mode s
    = Some (Some (ty, canonical)) ->
    eval_simple valuation canonical = eval_simple valuation s
    ∧ ∀ v : value,
        eval_simple valuation s = Some v ->
        type_satisfied statics valuation v ty.

(* In the machine: a [Simple] of a term may be replaced by the canonical
   element that the environment answers for the normal name mode. This
   is what Simplify does to every [Simple]
   ([Simplify_simple.simplify_simple]). *)
Definition type_simple_in_term_canonical_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (s canonical : simple) (ty : flambda_type),
    env_satisfies tenv statics vars ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
    = Some (Some (ty, canonical)) ->
    eval_simple vars canonical = eval_simple vars s.

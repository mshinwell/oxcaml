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


(* Typing environments and runs whose numbers are in range.

   This file is to be reviewed: the definition and the statements.
   The README.md of middle_end/flambda2/rocq/ explains valuation and in range.

   For [Get_tag] to relate a block to its tag, the tag must lie between 0
   and 255 ([relation_holds], FlambdaTypeMeaningSpec.v), and the join of
   environments makes such relations. Every state of the run of a
   well-formed unit is in range (FlambdaRangeSpec.v), but a valuation also
   gives values to variables that exist only in types, which the machine
   does not fix. [env_satisfies_strictly_in_range] asks for one in range.

   The statements say that:
   - it implies [env_satisfies_strictly] (FlambdaTypingEnvSpec.v);
   - under a valuation and a static environment in range, every block that
     a [Simple] evaluates to has a tag and fields in range, which suffices
     for the join's condition on tags ([blocks_have_tags]);
   - if the machine binds every variable that may occur in terms, a
     valuation that agrees with it binds each to the same value;
   - any machine satisfies [Typing_env.create] through a valuation in range;
   - the machine's variable environment itself serves as the valuation if it
     is in range, binds every variable that may occur in terms and strictly
     satisfies the given typing environment;
   - [env_satisfies_strictly_in_range] is kept by the functions of the
     typing environment below and by a growing static environment;
   - in an example, a machine in range satisfies an environment strictly,
     but through no valuation in range. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvExamplesSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Satisfaction through a valuation in range                                *)
(* ======================================================================== *)

(* The machine satisfies the typing environment as in
   [env_satisfies_strictly] (FlambdaTypingEnvSpec.v), through a valuation
   all of whose values are in range. *)
Definition env_satisfies_strictly_in_range (tenv : Typing_env.t)
    (statics : static_env) (vars : env) : Prop :=
  bound_in_terms tenv vars
  ∧ ∃ valuation : env,
      typing_env_satisfied_strictly statics valuation tenv
      ∧ agrees_in_terms tenv valuation vars
      ∧ env_in_range valuation.

Definition satisfies_in_range_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    env_satisfies_strictly_in_range tenv statics vars ->
    env_satisfies_strictly tenv statics vars.

(* ======================================================================== *)
(* What a valuation in range gives                                          *)
(* ======================================================================== *)

(* Under a static environment and a valuation in range, every block that
   a [Simple] evaluates to, made by a primitive or static, has a tag in
   range, hence a tag in the sense of [is_tag], and fields in range. *)
Definition in_range_blocks_have_tags_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (simple : simple) (v : value)
    (tag : Z) (fields : list value),
    statics_in_range statics ->
    env_in_range valuation ->
    eval_simple valuation simple = Some v ->
    block_of statics v = Some (tag, fields) ->
    tag_in_range tag = true
    ∧ is_tag tag
    ∧ ∀ field : value, field ∈ fields -> value_in_range field = true.

(* If the machine binds every variable that may occur in terms, a
   valuation that agrees with it binds each such variable to the same
   value. *)
Definition agrees_in_terms_has_value_statement : Prop :=
  ∀ (tenv : Typing_env.t) (valuation vars : env) (x : variable),
    bound_in_terms tenv vars ->
    agrees_in_terms tenv valuation vars ->
    in_scope_in_terms tenv x ->
    ∃ v : value, lookup x valuation = Some v ∧ lookup x vars = Some v.

(* ======================================================================== *)
(* Where it holds                                                           *)
(* ======================================================================== *)

(* Any machine satisfies [Typing_env.create], the environment that knows
   nothing, through a valuation in range. *)
Definition create_satisfies_in_range_statement : Prop :=
  ∀ (statics : static_env) (vars : env),
    env_satisfies_strictly_in_range Typing_env.create statics vars.

(* A machine whose variables bind every variable that may occur in terms,
   satisfy the typing environment strictly as a valuation, and are in range
   satisfies it through a valuation in range. *)
Definition satisfied_strictly_satisfies_in_range_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    bound_in_terms tenv vars ->
    typing_env_satisfied_strictly statics vars tenv ->
    env_in_range vars ->
    env_satisfies_strictly_in_range tenv statics vars.

(* ======================================================================== *)
(* The environment follows the term                                         *)
(* ======================================================================== *)

(* As in FlambdaTypingEnvRefinementSpec.v, each function of the typing
   environment below keeps [env_satisfies_strictly_in_range]. New values
   are assumed in range, as in a run in range ([step_in_range_statement]). *)

Definition increment_scope_satisfies_in_range_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    env_satisfies_strictly_in_range (Typing_env.increment_scope tenv) statics
      vars
    <-> env_satisfies_strictly_in_range tenv statics vars.

Definition add_variable_definition_satisfies_in_range_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (x : variable)
    (kind : flambda_kind) (v : value),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    kind_of_value v = kind ->
    value_in_range v = true ->
    env_satisfies_strictly_in_range tenv statics vars ->
    env_satisfies_strictly_in_range
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      statics ((x, v) :: vars).

Definition add_definitions_of_params_satisfies_in_range_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars vars' : env)
    (params : list (variable * flambda_kind)) (vs : list value),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    Forall2 (fun param v => kind_of_value v = snd param) params vs ->
    (∀ v : value, v ∈ vs -> value_in_range v = true) ->
    bind_params (map fst params) vs vars = Some vars' ->
    env_satisfies_strictly_in_range tenv statics vars ->
    env_satisfies_strictly_in_range
      (Typing_env.add_definitions_of_params tenv params) statics vars'.

Definition replace_equation_satisfies_in_range_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (x : variable)
    (ty : flambda_type),
    in_scope_in_terms tenv x ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    (∀ v : value, lookup x vars = Some v -> type_satisfied statics vars v ty)
    ->
    env_satisfies_strictly_in_range tenv statics vars ->
    env_satisfies_strictly_in_range
      (Typing_env.replace_equation tenv (Name_var x) ty) statics vars.

Definition add_alias_satisfies_in_range_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    (∀ x : variable,
      canonical_element1 = Var x ∨ canonical_element2 = Var x ->
      in_scope_in_terms tenv x) ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    eval_simple vars canonical_element1 = eval_simple vars canonical_element2
    ->
    env_satisfies_strictly_in_range tenv statics vars ->
    env_satisfies_strictly_in_range (Typing_env.add_alias_result_t result)
      statics vars.

(* [env_satisfies_strictly_in_range] is kept when the static environment
   grows, as it does when a program runs. *)
Definition satisfies_in_range_statics_extend_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics statics' : static_env) (vars : env),
    statics_extend statics statics' ->
    env_satisfies_strictly_in_range tenv statics vars ->
    env_satisfies_strictly_in_range tenv statics' vars.

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* The type of [example_p], a variable that exists only in types, requires
   its value to be the out-of-range tagged immediate of
   [example_big_number]. The type uses [tag_immediate] so that it is not an
   alias. [example_i] may occur in terms, and its type is [Is_int] of
   [example_p]. *)
Definition example_big_number : Z := 2 ^ 70.

Definition example_out_of_range_env : Typing_env.t :=
  let tenv := Typing_env.create in
  let tenv :=
    Typing_env.add_variable_definition tenv example_p Value
      Name_mode.in_types
  in
  let tenv :=
    Typing_env.replace_equation tenv (Name_var example_p)
      (tag_immediate (these_naked_immediates [example_big_number]))
  in
  let tenv :=
    Typing_env.add_variable_definition tenv example_i
      (Naked_number Kind_naked_immediate) Name_mode.normal
  in
  Typing_env.replace_equation tenv (Name_var example_i)
    (is_int_for_scrutinee (Name_var example_p)).

Definition example_out_of_range_vars : env :=
  [(example_i, Value_const (Naked_immediate 1))].

(* The environment satisfies its invariant and its types are well formed.
   The machine that binds [example_i] to 1 is in range and satisfies it
   strictly, but through no valuation in range: for the type of [example_i]
   to hold, a valuation that satisfies the environment strictly and agrees
   with the machine gives [example_p] a value, which its type puts out of
   range. *)
Definition example_out_of_range_statement : Prop :=
  typing_env_invariant example_out_of_range_env
  ∧ types_well_formed example_out_of_range_env
  ∧ env_satisfies_strictly example_out_of_range_env empty_static_env
      example_out_of_range_vars
  ∧ env_in_range example_out_of_range_vars
  ∧ ~ env_satisfies_strictly_in_range example_out_of_range_env
        empty_static_env example_out_of_range_vars.

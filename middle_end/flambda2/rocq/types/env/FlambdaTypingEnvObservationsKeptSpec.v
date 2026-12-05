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



(* This file states that some functions of [Typing_env] keep the
   observations of a typing environment, and that three lookups
   answer the same in two typing environments that have the same
   observations.

   "[t1] and [t2] have the same observations at [P]" means
   [same_observations_on P t1 t2]
   (FlambdaTypingEnvObservationsSpec.v): eighteen comparisons, of
   which the first five are at the names that have the property [P]
   and the other thirteen do not depend on [P]. Two typing
   environments can have the same observations and not be equal. A
   function keeps the observations when, applied with the same other
   arguments to two environments that have the same observations at
   [P], it answers two environments that have the same observations
   at [P]. The statements about functions that keep the observations
   and about the lookups are for every [P].

   Four functions keep the observations:
   [Typing_env.add_variable_definition],
   [Typing_env.add_symbol_definition], [Typing_env.replace_equation]
   and [Typing_env.add_to_code_age_relation]. The only premise is
   that the two environments have the same observations at [P]. The
   other arguments are not restricted: the variable with its kind and
   its name mode, the symbol, the name and the type of the equation,
   the new code id and the old code id, if there is one. In
   particular the variable need not be new, and the name of the
   equation need not have [P].

   [Typing_env.add_alias] does not keep the observations in general.
   When it makes a variable an alias of a symbol, it records for the
   variable the name mode of the entry of the variable in the map
   from names to types, or [In_types] where the variable has no
   entry. The third comparison is of the name mode that
   [Typing_env.binding_time_and_mode] answers. For a variable whose
   entry has a binding time that is at least
   [Binding_time.earliest_var] and before the least binding time of
   the environment, that answer is [In_types], whatever name mode
   the entry has. So two environments can have the same observations
   while their entries for such a variable have two name modes.

   - [out_of_scope_env mode] is such an environment. It is
     [Typing_env.create] after the variable 1 is defined with the
     name mode [mode] and [Typing_env.closure_env] then sets the
     least binding time after the binding time of the variable.
     [out_of_scope_same_observations_statement]: the environments
     for [Name_mode.Normal] and for [Name_mode.Phantom] have the same
     observations, at every name.
     [out_of_scope_add_alias_answers_statement]: for every [mode],
     [Typing_env.add_alias] of the variable 1 and the symbol 1 in
     [out_of_scope_env mode] answers [Some (Ok result)], with the
     variable as the name demoted, which is the name that becomes an
     alias, and the symbol as the canonical element.
     [out_of_scope_after_differ_statement]: the typing environments
     of the results for [Name_mode.Normal] and for
     [Name_mode.Phantom] do not have the same observations at any
     [P].
   - [add_alias_variable_symbol_early_min_statement] is the law under
     a premise. [t1] and [t2] have the same observations at [P];
     [Name_var x] has [P]; and the least binding time of [t1] is at
     most [Binding_time.earliest_var]. Under that bound no binding
     time is both at least [Binding_time.earliest_var] and before
     the least binding time, so for a variable that has an entry the
     third comparison is of the name mode of the entry. If
     [Typing_env.add_alias t1 (Var x) (Symbol m)] answers
     [Some (Ok result1)], then [Typing_env.add_alias t2 (Var x)
     (Symbol m)] answers [Some (Ok result2)] for a [result2] with
     the name demoted and the canonical element of [result1], and the
     typing environments of the two results have the same
     observations at [P]. The bound on the least binding time is
     asked of [t1] alone: the eighteenth comparison gives it for
     [t2].

   [min_binding_time_kept_statement] gives the bound. The least
   binding time of [Typing_env.create] is
   [Binding_time.earliest_var]. The four functions above and
   [Typing_env.increment_scope] keep the least binding time. For
   every two simples, where [Typing_env.add_alias] answers
   [Some (Ok result)], the typing environment of [result] has the
   least binding time of the environment given. So an environment
   made from [Typing_env.create] by these six functions has the
   bound. [Typing_env.closure_env] is not one of them: it sets the
   least binding time to the next binding time.

   Three lookups. For two environments that have the same
   observations at [P], [Typing_env.find] answers the same at a name
   that has [P], with any kind expected or none.
   [Typing_env.mem] answers the same at a name that has [P], and
   [Typing_env.mem_simple] at a constant and at a simple whose name
   has [P], each with any least name mode asked, or none.

   The proofs are in FlambdaTypingEnvObservationsKeptProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypingEnvObservationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Four functions that keep the observations                                *)
(* ======================================================================== *)

(* [t1] and [t2] have the same observations at [P]. Then so have the
   two environments after [Typing_env.add_variable_definition]
   defines the same variable in each, with the same kind and the same
   name mode. *)
Definition add_variable_definition_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (x : variable)
    (k : flambda_kind) (mode : Name_mode.t),
    same_observations_on P t1 t2 ->
    same_observations_on P (Typing_env.add_variable_definition t1 x k mode)
      (Typing_env.add_variable_definition t2 x k mode).

(* [t1] and [t2] have the same observations at [P]. Then so have the
   two environments after [Typing_env.add_symbol_definition] defines
   the same symbol in each. *)
Definition add_symbol_definition_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (m : symbol),
    same_observations_on P t1 t2 ->
    same_observations_on P (Typing_env.add_symbol_definition t1 m)
      (Typing_env.add_symbol_definition t2 m).

(* [t1] and [t2] have the same observations at [P]. Then so have the
   two environments after [Typing_env.replace_equation] gives the
   same name the same type in each. *)
Definition replace_equation_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (n : name)
    (ty : flambda_type),
    same_observations_on P t1 t2 ->
    same_observations_on P (Typing_env.replace_equation t1 n ty)
      (Typing_env.replace_equation t2 n ty).

(* [t1] and [t2] have the same observations at [P]. Then so have the
   two environments after [Typing_env.add_to_code_age_relation] is
   applied to each with the same new code id and the same old code
   id, if there is one. *)
Definition add_to_code_age_relation_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id),
    same_observations_on P t1 t2 ->
    same_observations_on P
      (Typing_env.add_to_code_age_relation t1 new_code_id old_code_id)
      (Typing_env.add_to_code_age_relation t2 new_code_id old_code_id).

(* ======================================================================== *)
(* The least binding time                                                   *)
(* ======================================================================== *)

(* The least binding time of [Typing_env.create] is
   [Binding_time.earliest_var]. Each of the four functions above keeps
   the least binding time. Where [Typing_env.add_alias] answers
   [Some (Ok result)], the typing environment of [result] has the
   least binding time of the environment given.
   [Typing_env.increment_scope] keeps the least binding time. *)
Definition min_binding_time_kept_statement : Prop :=
  Typing_env.min_binding_time Typing_env.create = Binding_time.earliest_var
  ∧ (∀ (t : Typing_env.t) (x : variable) (k : flambda_kind)
       (mode : Name_mode.t),
       Typing_env.min_binding_time
         (Typing_env.add_variable_definition t x k mode)
       = Typing_env.min_binding_time t)
  ∧ (∀ (t : Typing_env.t) (m : symbol),
       Typing_env.min_binding_time (Typing_env.add_symbol_definition t m)
       = Typing_env.min_binding_time t)
  ∧ (∀ (t : Typing_env.t) (n : name) (ty : flambda_type),
       Typing_env.min_binding_time (Typing_env.replace_equation t n ty)
       = Typing_env.min_binding_time t)
  ∧ (∀ (t : Typing_env.t) (new_code_id : code_id)
       (old_code_id : option code_id),
       Typing_env.min_binding_time
         (Typing_env.add_to_code_age_relation t new_code_id old_code_id)
       = Typing_env.min_binding_time t)
  ∧ (∀ (t : Typing_env.t) (s1 s2 : simple)
       (result : Typing_env.add_alias_result),
       Typing_env.add_alias t s1 s2 = Some (Ok result) ->
       Typing_env.min_binding_time (Typing_env.add_alias_result_t result)
       = Typing_env.min_binding_time t)
  ∧ (∀ t : Typing_env.t,
       Typing_env.min_binding_time (Typing_env.increment_scope t)
       = Typing_env.min_binding_time t).

(* ======================================================================== *)
(* A variable made an alias of a symbol                                     *)
(* ======================================================================== *)

(* [t1] and [t2] have the same observations at [P]; [Name_var x] has
   [P]; the least binding time of [t1] is at most
   [Binding_time.earliest_var]; and
   [Typing_env.add_alias t1 (Var x) (Symbol m)] answers
   [Some (Ok result1)]. Then [Typing_env.add_alias t2 (Var x)
   (Symbol m)] answers [Some (Ok result2)] for a [result2] with the
   name demoted and the canonical element of [result1], and the
   typing environments of the two results have the same observations
   at [P]. *)
Definition add_alias_variable_symbol_early_min_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (x : variable) (m : symbol)
    (result1 : Typing_env.add_alias_result),
    same_observations_on P t1 t2 ->
    P (Name_var x) ->
    (Typing_env.min_binding_time t1 <= Binding_time.earliest_var)%Z ->
    Typing_env.add_alias t1 (Var x) (Symbol m) = Some (Ok result1) ->
    ∃ result2 : Typing_env.add_alias_result,
      Typing_env.add_alias t2 (Var x) (Symbol m) = Some (Ok result2)
      ∧ Typing_env.demoted_name result2 = Typing_env.demoted_name result1
      ∧ Typing_env.canonical_element result2
        = Typing_env.canonical_element result1
      ∧ same_observations_on P (Typing_env.add_alias_result_t result1)
          (Typing_env.add_alias_result_t result2).

(* ======================================================================== *)
(* Without the premise on the least binding time                            *)
(* ======================================================================== *)

(* [Typing_env.create] after the variable 1 is defined with the kind
   [Value] and the name mode [mode]; then [Typing_env.closure_env]
   sets the least binding time to the next binding time, which is
   after the binding time of the variable. *)
Definition out_of_scope_env (mode : Name_mode.t) : Typing_env.t :=
  Typing_env.closure_env
    (Typing_env.add_variable_definition Typing_env.create 1%positive Value
       mode).

(* [Typing_env.add_alias] is applied to the variable 1 and the symbol
   1 in [out_of_scope_env mode]. Where the answer is
   [Some (Ok result)], this is the typing environment of [result];
   for any other answer it is [Typing_env.create].
   [out_of_scope_add_alias_answers_statement] says that the answer is
   [Some (Ok result)] for every [mode]. *)
Definition after_alias_of_out_of_scope (mode : Name_mode.t) : Typing_env.t :=
  match Typing_env.add_alias (out_of_scope_env mode) (Var 1%positive)
          (Symbol 1%positive)
  with
  | Some (Ok result) => Typing_env.add_alias_result_t result
  | _ => Typing_env.create
  end.

(* [out_of_scope_env Name_mode.Normal] and
   [out_of_scope_env Name_mode.Phantom] have the same observations,
   at every name. *)
Definition out_of_scope_same_observations_statement : Prop :=
  same_observations (out_of_scope_env Name_mode.Normal)
    (out_of_scope_env Name_mode.Phantom).

(* For every [mode], [Typing_env.add_alias] of the variable 1 and the
   symbol 1 in [out_of_scope_env mode] answers [Some (Ok result)],
   with the variable 1 as the name demoted and the symbol 1 as the
   canonical element. *)
Definition out_of_scope_add_alias_answers_statement : Prop :=
  ∀ mode : Name_mode.t,
    match Typing_env.add_alias (out_of_scope_env mode) (Var 1%positive)
            (Symbol 1%positive)
    with
    | Some (Ok result) =>
      Typing_env.demoted_name result = Name_var 1%positive
      ∧ Typing_env.canonical_element result = Symbol 1%positive
    | _ => False
    end.

(* For every [P], [after_alias_of_out_of_scope Name_mode.Normal] and
   [after_alias_of_out_of_scope Name_mode.Phantom] do not have the
   same observations at [P]. *)
Definition out_of_scope_after_differ_statement : Prop :=
  ∀ P : name -> Prop,
    ~ same_observations_on P (after_alias_of_out_of_scope Name_mode.Normal)
        (after_alias_of_out_of_scope Name_mode.Phantom).

(* ======================================================================== *)
(* Three lookups                                                            *)
(* ======================================================================== *)

(* [t1] and [t2] have the same observations at [P], and [n] has [P].
   Then [Typing_env.find] answers the same for [n] in the two, with
   the same kind expected or with none. *)
Definition find_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (n : name)
    (expected_kind : option flambda_kind),
    same_observations_on P t1 t2 ->
    P n ->
    Typing_env.find t1 n expected_kind = Typing_env.find t2 n expected_kind.

(* [t1] and [t2] have the same observations at [P], and [n] has [P].
   Then [Typing_env.mem] answers the same for [n] in the two, with
   the same least name mode asked or with none. *)
Definition mem_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t)
    (min_name_mode : option Name_mode.t) (n : name),
    same_observations_on P t1 t2 ->
    P n ->
    Typing_env.mem min_name_mode t1 n = Typing_env.mem min_name_mode t2 n.

(* [t1] and [t2] have the same observations at [P], and [s] is a
   constant or a simple whose name has [P]. Then
   [Typing_env.mem_simple] answers the same for [s] in the two, with
   the same least name mode asked or with none. *)
Definition mem_simple_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t)
    (min_name_mode : option Name_mode.t) (s : simple),
    same_observations_on P t1 t2 ->
    (∀ n : name, name_of_simple s = Some n -> P n) ->
    Typing_env.mem_simple min_name_mode t1 s
    = Typing_env.mem_simple min_name_mode t2 s.

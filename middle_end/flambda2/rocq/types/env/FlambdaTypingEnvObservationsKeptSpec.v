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



(* This file gives laws for the observations of typing environments.

   "[t1] and [t2] have the same observations at [P]" means
   [same_observations_on P t1 t2] (FlambdaTypingEnvObservationsSpec.v). A
   function keeps the observations when, given two such environments and
   the same other arguments, it answers two such environments.

   [Typing_env.add_variable_definition], [Typing_env.add_symbol_definition],
   [Typing_env.replace_equation] and [Typing_env.add_to_code_age_relation]
   keep the observations, whatever their other arguments.
   [Typing_env.add_alias] keeps them when it makes a variable that has [P]
   an alias of a symbol, if the least binding time of the environment is at
   most [Binding_time.earliest_var]. [min_binding_time_kept_statement] gives
   that bound for an environment made from [Typing_env.create] by the
   functions above and [Typing_env.increment_scope]. Without the bound the
   law can fail: in [out_of_scope_env], [Typing_env.binding_time_and_mode]
   gives the variable 1 the name mode [In_types], since it is bound before
   the least binding time, but [Typing_env.add_alias] records the name mode
   of its entry.

   In two environments that have the same observations at [P],
   [Typing_env.find] and [Typing_env.mem] answer the same at a name that has
   [P], and [Typing_env.mem_simple] at a constant or a simple whose name has
   [P]. The proofs are in FlambdaTypingEnvObservationsKeptProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypingEnvObservationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Four functions that keep the observations                                *)
(* ======================================================================== *)

(* [Typing_env.add_variable_definition] keeps the observations. *)
Definition add_variable_definition_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (x : variable)
    (k : flambda_kind) (mode : Name_mode.t),
    same_observations_on P t1 t2 ->
    same_observations_on P (Typing_env.add_variable_definition t1 x k mode)
      (Typing_env.add_variable_definition t2 x k mode).

(* [Typing_env.add_symbol_definition] keeps the observations. *)
Definition add_symbol_definition_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (m : symbol),
    same_observations_on P t1 t2 ->
    same_observations_on P (Typing_env.add_symbol_definition t1 m)
      (Typing_env.add_symbol_definition t2 m).

(* [Typing_env.replace_equation] keeps the observations. *)
Definition replace_equation_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (n : name)
    (ty : flambda_type),
    same_observations_on P t1 t2 ->
    same_observations_on P (Typing_env.replace_equation t1 n ty)
      (Typing_env.replace_equation t2 n ty).

(* [Typing_env.add_to_code_age_relation] keeps the observations. *)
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

(* [Typing_env.create] has the least binding time
   [Binding_time.earliest_var]. The four functions above,
   [Typing_env.increment_scope] and successful calls of [Typing_env.add_alias]
   keep it. *)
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

(* Suppose [t1] and [t2] have the same observations at [P], [Name_var x]
   has [P] and [t1] meets the bound below. If [Typing_env.add_alias]
   succeeds in [t1], it succeeds in [t2] with the same name demoted,
   canonical element and observations at [P]. *)
Definition add_alias_variable_symbol_early_min_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (x : variable) (m : symbol)
    (result1 : Typing_env.add_alias_result),
    same_observations_on P t1 t2 ->
    P (Name_var x) ->
    (* CR-someday mshinwell: This premise leaves out environments whose
       least binding time is after [Binding_time.earliest_var], such as one
       that [Typing_env.closure_env] gives after a variable is defined
       ([out_of_scope_after_differ_statement]). *)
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

(* The variable 1 is defined in [Typing_env.create] with the kind [Value]
   and the name mode [mode]. Then [Typing_env.closure_env] sets the least
   binding time after the binding time of the variable. *)
Definition out_of_scope_env (mode : Name_mode.t) : Typing_env.t :=
  Typing_env.closure_env
    (Typing_env.add_variable_definition Typing_env.create 1%positive Value
       mode).

(* [Typing_env.add_alias] makes the variable 1 an alias of the symbol 1 in
   [out_of_scope_env mode]; this is the environment it answers on success,
   and [Typing_env.create] otherwise, a case that
   [out_of_scope_add_alias_answers_statement] rules out. *)
Definition after_alias_of_out_of_scope (mode : Name_mode.t) : Typing_env.t :=
  match Typing_env.add_alias (out_of_scope_env mode) (Var 1%positive)
          (Symbol 1%positive)
  with
  | Some (Ok result) => Typing_env.add_alias_result_t result
  | _ => Typing_env.create
  end.

(* [out_of_scope_env Name_mode.Normal] and
   [out_of_scope_env Name_mode.Phantom] have the same observations at every
   name. *)
Definition out_of_scope_same_observations_statement : Prop :=
  same_observations (out_of_scope_env Name_mode.Normal)
    (out_of_scope_env Name_mode.Phantom).

(* In [out_of_scope_env mode], [Typing_env.add_alias] makes the variable 1
   an alias of the symbol 1, the canonical element. *)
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

(* [after_alias_of_out_of_scope Name_mode.Normal] and
   [after_alias_of_out_of_scope Name_mode.Phantom] do not have the same
   observations at any [P]. *)
Definition out_of_scope_after_differ_statement : Prop :=
  ∀ P : name -> Prop,
    ~ same_observations_on P (after_alias_of_out_of_scope Name_mode.Normal)
        (after_alias_of_out_of_scope Name_mode.Phantom).

(* ======================================================================== *)
(* Three lookups                                                            *)
(* ======================================================================== *)

(* [Typing_env.find] answers the same in two environments that have the
   same observations at [P], at a name that has [P]. *)
Definition find_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (n : name)
    (expected_kind : option flambda_kind),
    same_observations_on P t1 t2 ->
    P n ->
    Typing_env.find t1 n expected_kind = Typing_env.find t2 n expected_kind.

(* [Typing_env.mem] answers the same in two environments that have the
   same observations at [P], at a name that has [P]. *)
Definition mem_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t)
    (min_name_mode : option Name_mode.t) (n : name),
    same_observations_on P t1 t2 ->
    P n ->
    Typing_env.mem min_name_mode t1 n = Typing_env.mem min_name_mode t2 n.

(* [Typing_env.mem_simple] answers the same in two environments that have
   the same observations at [P], at a constant or at a simple whose name
   has [P]. *)
Definition mem_simple_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t)
    (min_name_mode : option Name_mode.t) (s : simple),
    same_observations_on P t1 t2 ->
    (∀ n : name, name_of_simple s = Some n -> P n) ->
    Typing_env.mem_simple min_name_mode t1 s
    = Typing_env.mem_simple min_name_mode t2 s.

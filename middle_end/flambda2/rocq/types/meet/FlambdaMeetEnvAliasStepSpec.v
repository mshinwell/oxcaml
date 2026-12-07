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



(* The environment after an equation that makes a new variable an alias.

   Simplify adds such an equation when it binds a variable to a simple. The
   statements here give a variable [x], which a typing environment has just
   defined at the kind [k], the alias type [alias_type_of k s] of a simple
   [s]. Let [A] be the typing environment in the result of
   [Typing_env.add_alias] for [x] and [s], and let [E] be
   [Typing_env.replace_equation A (Name_var x) (alias_type_of k s)]. Under
   the premises of the statements, [Meet_env.add_equation] (FlambdaMeetEnv.v)
   answers [Some (Meet_env.create E)], and [Flambda2_types.add_equation]
   (FlambdaMeet.v), which calls it with [Meet.meet_expanded_head], answers
   [Some E].

   [E] is [A] with two more entries, both giving [x] the alias type: one at
   the front of the map from names to types, with the binding time and the
   name mode that [x] has in [A], and one at the front of the equations of
   the current level.

   The proofs are in FlambdaMeetEnvAliasStepProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type of the simple                                                   *)
(* ======================================================================== *)

(* [Typing_env.find] answers a type for the name [n] at the kind [k]. The
   type is not an alias, and the description of its expanded type
   ([Expanded_type.of_non_alias_type]) is [Unknown] or [Ok]. *)
Definition name_type_found (tenv : Typing_env.t) (k : flambda_kind)
    (n : name) : Prop :=
  ∃ (ty : flambda_type) (e : Expanded_type.t),
    (* CR-someday mshinwell: [name_type_found] leaves out names whose lookup
       at [k] fails or answers an alias type or a type whose description is
       [Bottom]: the statements of this file do not cover them. *)
    Typing_env.find tenv n (Some k) = Some ty
    ∧ Expanded_type.of_non_alias_type ty = Some e
    ∧ Expanded_type.descr e <> Bottom.

(* [simple_type_found] is the condition on the type of the simple [s] that
   [x] becomes an alias of. *)
Definition simple_type_found (tenv : Typing_env.t) (k : flambda_kind)
    (s : simple) : Prop :=
  match s with
  | Const _ => True
  | Var y => name_type_found tenv k (Name_var y)
  | Symbol sym => name_type_found tenv k (Name_symbol sym)
  end.

(* ======================================================================== *)
(* The environment after the equation                                       *)
(* ======================================================================== *)

(* Under the premises, adding the alias equation for [x] with
   [Meet_env.add_equation] answers [Some (Meet_env.create E)], with [E] as in
   the head comment. *)
Definition add_equation_alias_of_new_variable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (s : simple)
    (result : Typing_env.add_alias_result),
    let defined :=
      Typing_env.add_variable_definition tenv x k Name_mode.normal
    in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv s = s ->
    Typing_env.add_alias defined (Var x) s = Some (Ok result) ->
    Typing_env.demoted_name result = Name_var x ->
    Typing_env.canonical_element result = s ->
    simple_type_found tenv k s ->
    Meet_env.add_equation (Meet_env.create defined) (Name_var x)
      (alias_type_of k s) (Meet.meet_expanded_head join choices fuel)
    = Some
        (Meet_env.create
           (Typing_env.replace_equation
              (Typing_env.add_alias_result_t result) (Name_var x)
              (alias_type_of k s))).

(* Under the same premises, [Flambda2_types.add_equation] answers [Some E],
   for the same environment [E]. *)
Definition types_add_equation_alias_of_new_variable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (s : simple)
    (result : Typing_env.add_alias_result),
    let defined :=
      Typing_env.add_variable_definition tenv x k Name_mode.normal
    in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv s = s ->
    Typing_env.add_alias defined (Var x) s = Some (Ok result) ->
    Typing_env.demoted_name result = Name_var x ->
    Typing_env.canonical_element result = s ->
    simple_type_found tenv k s ->
    Flambda2_types.add_equation join choices fuel defined (Name_var x)
      (alias_type_of k s)
    = Some
        (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
           (Name_var x) (alias_type_of k s)).

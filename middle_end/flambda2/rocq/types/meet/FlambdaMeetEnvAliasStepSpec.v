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



(* The environment after an equation that makes a new variable an
   alias.

   This file states the result of giving a variable [x], which a
   typing environment has just defined at the kind [k], the alias
   type [alias_type_of k s] of a simple [s]. Simplify adds such an
   equation when it binds a variable to a simple.

   [Meet_env.add_equation] (FlambdaMeetEnv.v) adds an equation to an
   environment of the meet. [Flambda2_types.add_equation]
   (FlambdaMeet.v) starts from a typing environment and calls
   [Meet_env.add_equation] with
   [Meet.meet_expanded_head join choices fuel]. The statements are for
   every join, for all choices of the meet and for every fuel that is
   not zero.

   Let [A] be the typing environment in the result that
   [Typing_env.add_alias] answers for [x] and [s], and let [E] be
   [Typing_env.replace_equation A (Name_var x) (alias_type_of k s)].
   Under the premises, [Meet_env.add_equation] answers
   [Some (Meet_env.create E)] and [Flambda2_types.add_equation]
   answers [Some E]. Compared with [A], [E] has two more list
   entries. At the front of the map from names to types, [x] has the
   alias type, with the binding time and the name mode that it has in
   [A]. At the front of the equations of the current level, [x] has
   the alias type. Every other field of [E] is that of [A].

   The premises are sufficient for that answer. The environment
   before the definition of [x] is not bottom, and its map from names
   to types has no entry for [x]. In its aliases, [x] and [s] are
   their own canonical elements, with the name mode ignored.
   [Typing_env.add_alias] answers a result in which [x] is the name
   demoted, the name that is no longer canonical, and [s] is the
   canonical element. If [s] is a name, [Typing_env.find] answers a
   type for it at the kind [k], the type is not an alias, and the
   description of the type is [Unknown] or [Ok]
   ([simple_type_found]); for a constant, [simple_type_found] holds
   at every kind. The fuel is not zero. Under these premises the
   function meets the type that [x] has after its definition, which
   is the unknown type of [k], with the type of [s], and the meet
   answers the environment that it is given.

   The proofs are in FlambdaMeetEnvAliasStepProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type of the simple                                                   *)
(* ======================================================================== *)

(* [Typing_env.find] answers a type for the name [n] at the kind [k].
   The type is not an alias: [Expanded_type.of_non_alias_type] answers
   an expanded type [e] for it. The description of [e] is [Unknown] or
   [Ok]. *)
Definition name_type_found (tenv : Typing_env.t) (k : flambda_kind)
    (n : name) : Prop :=
  ∃ (ty : flambda_type) (e : Expanded_type.t),
    Typing_env.find tenv n (Some k) = Some ty
    ∧ Expanded_type.of_non_alias_type ty = Some e
    ∧ Expanded_type.descr e <> Bottom.

(* For a variable or a symbol, [simple_type_found] is
   [name_type_found] of its name. For a constant, [simple_type_found]
   holds at every kind. *)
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

(* The bottom flag of [tenv] is false, and the map from names to
   types of [tenv] has no entry for the variable [x]. In the aliases
   of [tenv], [Var x] and the simple [s] are their own canonical
   elements, with the name mode ignored. [defined] is [tenv] after the
   definition of [x] at the kind [k] with the normal name mode.
   [Typing_env.add_alias defined (Var x) s] answers [Some (Ok result)];
   in [result], [Name_var x] is the name demoted and [s] is the
   canonical element. If [s] is a variable or a symbol, [tenv] has a
   type for it at the kind [k] that is not an alias and whose
   description is [Unknown] or [Ok] ([simple_type_found]). The fuel is
   not zero. Then [Meet_env.add_equation], from
   [Meet_env.create defined], on [Name_var x] and [alias_type_of k s],
   with [Meet.meet_expanded_head join choices fuel] for the meet,
   answers [Some (Meet_env.create E)], where [E] is
   [Typing_env.replace_equation] of the typing environment of
   [result], of [Name_var x] and of [alias_type_of k s]. *)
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

(* Under the same premises, [Flambda2_types.add_equation] on
   [defined], [Name_var x] and [alias_type_of k s] answers [Some E],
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

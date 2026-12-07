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



(* The environment after a new variable is given a type that has a head.

   [Typing_env.add_variable_definition] defines a variable [x] at a kind
   [k], and an equation then gives [x] a type [ty] of the kind [k] that
   has a head: [ty] is not an alias, and its description is neither
   [Unknown] nor [Bottom]. For example, when Simplify binds a variable to
   the making of an immutable block, it gives the variable the type that
   [immutable_block] (FlambdaTypeGrammar.v) makes.

   [Meet_env.add_equation] (FlambdaMeetEnv.v) adds an equation to an
   environment of the meet. [Flambda2_types.add_equation] (FlambdaMeet.v)
   calls it from a typing environment, with
   [Meet.meet_expanded_head join choices fuel] for the meet. The
   statements hold for every join, all choices of the meet and every fuel
   that is not zero. Take the typing environment after the definition,
   with the type of [x] replaced by [ty] ([Typing_env.replace_equation]).
   Under the premises, [Flambda2_types.add_equation] answers [Some] of it,
   and [Meet_env.add_equation] answers [Some] of the environment of the
   meet that [Meet_env.create] makes of it. Among the premises,
   [must_be_singleton ty] answers [Some None]: [ty] does not show one
   constant for its only value. The last statement is the case of the
   type that [immutable_block] makes.

   The proofs are in FlambdaMeetEnvEquationOfNewVariableProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* A type that has a head                                                   *)
(* ======================================================================== *)

(* [ty] is not an alias, and the description of the expanded type that
   [Expanded_type.of_non_alias_type] answers for it is [Ok] of a head. *)
Definition type_has_head (ty : flambda_type) : Prop :=
  ∃ (e : Expanded_type.t) (head : Expanded_type.head),
    Expanded_type.of_non_alias_type ty = Some e
    ∧ Expanded_type.descr e = Ok head.

(* ======================================================================== *)
(* The environment after the equation                                       *)
(* ======================================================================== *)

(* [Meet_env.add_equation], from [Meet_env.create defined], replaces the
   type of [x] by [ty]. The definition gives [x] the unknown type of [k],
   and the meet of [ty] with it answers that its result is [ty]. *)
Definition add_equation_head_of_new_variable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t) (ty : flambda_type),
    let defined := Typing_env.add_variable_definition tenv x k name_mode in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
    kind ty = k ->
    type_has_head ty ->
    must_be_singleton ty = Some None ->
    Meet_env.add_equation (Meet_env.create defined) (Name_var x) ty
      (Meet.meet_expanded_head join choices fuel)
    = Some
        (Meet_env.create
           (Typing_env.replace_equation defined (Name_var x) ty)).

(* Under the same premises, [Flambda2_types.add_equation] answers [Some]
   of the typing environment in which the type of [x] is replaced by [ty]. *)
Definition types_add_equation_head_of_new_variable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t) (ty : flambda_type),
    let defined := Typing_env.add_variable_definition tenv x k name_mode in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
    kind ty = k ->
    type_has_head ty ->
    must_be_singleton ty = Some None ->
    Flambda2_types.add_equation join choices fuel defined (Name_var x) ty
    = Some (Typing_env.replace_equation defined (Name_var x) ty).

(* ======================================================================== *)
(* The type of the immutable blocks of one tag                              *)
(* ======================================================================== *)

(* The case of the type that [immutable_block] makes, for either value of
   the uniqueness flag, at a variable defined at the kind [Value]. *)
Definition add_equation_immutable_block_of_new_variable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (is_unique : bool) (tag : Z)
    (shape : block_shape) (alloc_mode : Alloc_mode.t)
    (fields : list flambda_type),
    let defined :=
      Typing_env.add_variable_definition tenv x Value Name_mode.normal
    in
    let ty := immutable_block is_unique tag shape alloc_mode fields in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
    Flambda2_types.add_equation join choices fuel defined (Name_var x) ty
    = Some (Typing_env.replace_equation defined (Name_var x) ty).

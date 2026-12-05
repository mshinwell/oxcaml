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



(* This file describes the typing environment after two operations.
   First [Typing_env.add_symbol_definition] defines a symbol [m] that
   has no entry in the map from names to types of the environment.
   Then an equation gives [m] a type [ty] of the form
   [non_null_value head]. Such a type is not an alias. It does not
   allow null, and its description of the values that are not null
   is [Ok head], not [Unknown] or [Bottom]. For example, when
   Simplify gives a type to a static immutable block, it defines the
   symbol of the block and adds an equation that gives the symbol the
   type that [immutable_block] makes.

   [Meet_env.add_equation] (FlambdaMeetEnv.v) adds an equation to an
   environment of the meet. [Flambda2_types.add_equation]
   (FlambdaMeet.v) starts from a typing environment and calls
   [Meet_env.add_equation] with
   [Meet.meet_expanded_head join choices fuel]. The statements are for
   every join, for all choices of the meet and for every fuel that is
   not zero.

   Let [defined] be the environment after the definition of [m], and
   let [E] be
   [Typing_env.replace_equation defined (Name_symbol m) ty]. Under
   the premises, [Meet_env.add_equation], from
   [Meet_env.create defined], on [Name_symbol m] and [ty], answers
   [Some (Meet_env.create E)], and [Flambda2_types.add_equation], on
   [defined], [Name_symbol m] and [ty], answers [Some E].

   The premises are sufficient for that answer. Let [tenv] be the
   environment before the definition of [m]. Its bottom flag is
   false, and its map from names to types has no entry for [m]. The
   canonical element of [Symbol m] in [tenv], with the name mode
   ignored, is [Symbol m]. [must_be_singleton ty] answers
   [Some None]: [ty] does not show one constant for its only value.
   The fuel is not zero. Under these premises
   [Typing_env.find defined (Name_symbol m) (Some Value)] answers
   [Some any_non_null_value]. That type does not allow null, and its
   description of the values that are not null is [Unknown].
   [Meet_env.add_equation] meets [ty] with that type. The meet
   answers that its result is its left input, with the environment
   that it is given, and [Meet_env.add_equation] replaces the type of
   [m] by [ty]. Where the map has an entry for [m],
   [Typing_env.find] does not take the default-type branch; these
   statements do not cover that case.

   The last statement is the case of the type that [immutable_block]
   (FlambdaTypeGrammar.v) makes, for every uniqueness flag, tag,
   shape, allocation mode and list of the types of the fields.

   The proofs are in FlambdaMeetEnvEquationOfNewSymbolProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment after the equation                                       *)
(* ======================================================================== *)

(* The bottom flag of [tenv] is false, and the map from names to
   types of [tenv] has no entry for the symbol [m]. The canonical
   element of [Symbol m] in [tenv], with the name mode ignored, is
   [Symbol m]. [defined] is [tenv] after the definition of [m]. [ty]
   is [non_null_value head], and [must_be_singleton ty] answers
   [Some None]. The fuel is not zero. Then [Meet_env.add_equation],
   from [Meet_env.create defined], on [Name_symbol m] and [ty], with
   [Meet.meet_expanded_head join choices fuel] for the meet, answers
   [Some (Meet_env.create E)], where [E] is
   [Typing_env.replace_equation defined (Name_symbol m) ty]. *)
Definition add_equation_non_null_head_of_new_symbol_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (m : symbol) (head : head_of_kind_value_non_null),
    let defined := Typing_env.add_symbol_definition tenv m in
    let ty := non_null_value head in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types tenv)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    must_be_singleton ty = Some None ->
    Meet_env.add_equation (Meet_env.create defined) (Name_symbol m) ty
      (Meet.meet_expanded_head join choices fuel)
    = Some
        (Meet_env.create
           (Typing_env.replace_equation defined (Name_symbol m) ty)).

(* Under the same premises,
   [Flambda2_types.add_equation join choices fuel defined
   (Name_symbol m) ty] answers [Some E], for the same environment
   [E]. *)
Definition types_add_equation_non_null_head_of_new_symbol_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (m : symbol) (head : head_of_kind_value_non_null),
    let defined := Typing_env.add_symbol_definition tenv m in
    let ty := non_null_value head in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types tenv)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    must_be_singleton ty = Some None ->
    Flambda2_types.add_equation join choices fuel defined (Name_symbol m) ty
    = Some (Typing_env.replace_equation defined (Name_symbol m) ty).

(* ======================================================================== *)
(* The type of the immutable blocks of one tag                              *)
(* ======================================================================== *)

(* The bottom flag of [tenv] is false, the map from names to types of
   [tenv] has no entry for the symbol [m], and the canonical element
   of [Symbol m] in [tenv], with the name mode ignored, is
   [Symbol m]. [defined] is [tenv] after the definition of [m]. [ty]
   is [immutable_block is_unique tag shape alloc_mode fields], for
   either value of the uniqueness flag [is_unique]. The fuel is not
   zero. Then [Flambda2_types.add_equation join choices fuel defined
   (Name_symbol m) ty] answers
   [Some (Typing_env.replace_equation defined (Name_symbol m) ty)]. *)
Definition add_equation_immutable_block_of_new_symbol_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (m : symbol) (is_unique : bool) (tag : Z)
    (shape : block_shape) (alloc_mode : Alloc_mode.t)
    (fields : list flambda_type),
    let defined := Typing_env.add_symbol_definition tenv m in
    let ty := immutable_block is_unique tag shape alloc_mode fields in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types tenv)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    Flambda2_types.add_equation join choices fuel defined (Name_symbol m) ty
    = Some (Typing_env.replace_equation defined (Name_symbol m) ty).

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


(* The typing environment after an equation on a newly defined symbol.

   Simplify defines a symbol [m], then adds an equation that gives [m] a
   type [ty] of the form [non_null_value head], a type of values that are
   not null, which [head] describes: for example the type that
   [immutable_block] (FlambdaTypeGrammar.v) makes, for a static immutable
   block. The statements say that the equation replaces the type of [m] in
   [defined], the environment [tenv] after the definition of [m]. The meet
   is [Meet.meet_expanded_head join choices fuel], for every join and record
   of choices, at a fuel that is not zero.

   The statements assume that [tenv] is not bottom, that its map from names
   to types has no entry for [m], and that [Symbol m] is its own canonical
   element, the name mode ignored. The first two also assume that
   [must_be_singleton ty] answers [Some None]: [ty] does not show one
   constant as its only value. Under these premises [m] has in [defined]
   the type [any_non_null_value], which says only that the value is not
   null; the meet of [ty] with that type selects its left input, [ty], and
   leaves the environment as it is.

   The proofs are in FlambdaMeetEnvEquationOfNewSymbolProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment after the equation                                       *)
(* ======================================================================== *)

(* [Meet_env.add_equation], from [Meet_env.create defined], answers the meet
   environment of [Typing_env.replace_equation defined (Name_symbol m) ty]. *)
Definition add_equation_non_null_head_of_new_symbol_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (m : symbol) (head : head_of_kind_value_non_null),
    let defined := Typing_env.add_symbol_definition tenv m in
    let ty := non_null_value head in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    (* CR-someday mshinwell: The premise that [Typing_env.names_to_types tenv]
       has no entry for [m] leaves out a symbol that the map already types,
       where [Typing_env.find] does not take the branch of the default type.
       The three statements of this file share this premise. *)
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

(* Under the same premises, [Flambda2_types.add_equation] answers
   [Typing_env.replace_equation defined (Name_symbol m) ty]. *)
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

(* [Flambda2_types.add_equation] replaces the type of [m] by the type that
   [immutable_block] makes. *)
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

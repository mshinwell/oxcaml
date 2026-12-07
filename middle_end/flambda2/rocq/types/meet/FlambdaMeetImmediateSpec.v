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

(* The meet of two heads of naked immediates.

   This file is to be reviewed: the statements, which are about
   [meet_head_of_kind_naked_immediate] of FlambdaMeet.v and the two
   functions that it is made of. The proofs are in
   FlambdaMeetImmediateProofs.v, which needs no review.

   A head of naked immediates holds the numbers that the value may be,
   if they are known, and relations: pairs of a relation ([Is_null],
   [Is_int] or [Get_tag]) and a name, each constraining the number by
   its relation to the value of the name. The meet reduces both heads
   in the environment ([reduce_head_of_kind_naked_immediate]), meets
   their numbers and puts their relations together. Then
   [reduce_inverse_relations] adds to the environment what the met
   numbers say of the name of each relation that no input head already
   pairs with exactly those numbers: for example, the name of an
   [Is_null] that can only be 0 is not null.

   A head fits an environment ([type_fits], FlambdaMeetSpec.v) when the type
   that it makes fits it. The main statement,
   [meet_head_of_kind_naked_immediate_ok_statement], gives [part_meet_ok]
   (FlambdaMeetStepsSpec.v) of the meet: on heads that fit an environment
   passing [typing_env_fits], any head returned fits the returned environment.
   With valid statics and a valuation that strictly satisfies the input
   environment, an answering meet preserves every common value under some
   valuation agreeing with the first on the known variables. It assumes that the
   [Get_tag] step builds its type with [immediate_or_blocks_with_these_tags],
   and that the meet of expanded types has its two contracts and, on two types
   of different kinds, returns no environment other than the one it was given.
   Adding an equation on a name whose canonical element is a constant runs that
   meet on the type added and the type of the constant, and a type does not give
   the kind of the name of a relation. The README.md of
   middle_end/flambda2/rocq/ explains contract and fuel. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetStepsSpec.
Import ListNotations.

(* The type that a head of naked immediates makes. *)
Definition naked_immediate_head_type (head : head_of_kind_naked_immediate)
    : flambda_type :=
  Type_naked_immediate (Ok (No_alias head)).

(* In an environment that passes [typing_env_fits],
   [reduce_head_of_kind_naked_immediate] keeps the fit of a head. *)
Definition reduce_head_of_kind_naked_immediate_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (head head' : head_of_kind_naked_immediate),
    typing_env_fits tenv ->
    type_fits tenv (naked_immediate_head_type head) ->
    reduce_head_of_kind_naked_immediate tenv head = Or_bottom.Ok head' ->
    type_fits tenv (naked_immediate_head_type head').

(* On two types of different kinds, a meet of expanded types that
   returns an environment returns the one it was given. *)
(* CR mshinwell: this is said of the meet as it is transcribed, and it
   is what the compiler does: an assertion fails where two heads are
   of different kinds, and where one of the two types is unknown the
   other is answered with the environment as it was. It is supposed
   here so that nothing is asked of the kinds of the names of
   relations, on which a type that fits says nothing (decisions D10,
   D12 and D32: on kinds the model asks no more than the compiler
   checks). The other way is a premise that those names are of kind
   value, in [type_fits]. *)
Definition meet_expanded_head_other_kinds (meet_head : meet_expanded_head)
    : Prop :=
  ∀ (menv menv' : Meet_env.t) (expanded1 expanded2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    kind (Expanded_type.to_type expanded1)
    <> kind (Expanded_type.to_type expanded2) ->
    meet_head menv expanded1 expanded2 = Some (Meet_result.Ok r menv') ->
    menv' = menv.

(* The transcribed meet of expanded types has
   [meet_expanded_head_other_kinds], whatever the join, the choices and
   the fuel. *)
Definition meet_expanded_head_fuel_other_kinds_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    meet_expanded_head_other_kinds
      (Meet.meet_expanded_head join choices fuel).

(* [meet_head_of_kind_naked_immediate] satisfies [part_meet_ok] for any
   value [v], if the [Get_tag] step builds its type with
   [immediate_or_blocks_with_these_tags] and [mh] has three properties. *)
Definition meet_head_of_kind_naked_immediate_ok_statement : Prop :=
  ∀ (choices : meet_choices) (mh : meet_expanded_head) (v : value),
    (* CR-someday mshinwell: This premise leaves out the compiler's type
       for the [Get_tag] step, [blocks_with_these_tags], with which the
       step is not sound ([get_tag_reduction_unsound_statement],
       FlambdaMeetSpec.v). *)
    type_of_get_tag_scrutinee choices = immediate_or_blocks_with_these_tags ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    meet_expanded_head_other_kinds mh ->
    part_meet_ok
      (fun (tenv : Typing_env.t) (head : head_of_kind_naked_immediate) =>
         type_fits tenv (naked_immediate_head_type head))
      (fun (statics : static_env) (valuation : env)
           (head : head_of_kind_naked_immediate) =>
         type_satisfied statics valuation v (naked_immediate_head_type head))
      (meet_head_of_kind_naked_immediate choices mh).

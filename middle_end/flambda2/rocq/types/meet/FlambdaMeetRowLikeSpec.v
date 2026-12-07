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


(* What the meets of the rows of blocks and of closures must satisfy.

   This file is to be reviewed: the statement and the proposition,
   which are about [meet_row_like_for_blocks] and
   [meet_row_like_for_closures] of FlambdaMeet.v.
   FlambdaMeetRowLikeProofs.v needs no review.

   Both state [type_part_meet_ok] (FlambdaMeetHeadsSpec.v) of a meet:
   each call that answers, on an environment that passes [typing_env_fits]
   and two rows whose types pass [type_fits] there, answers as
   [meet_call_ok] (FlambdaMeetStepsSpec.v) asks. They are the two premises
   on rows of [meet_value_heads_ok_statement] (FlambdaMeetHeadsSpec.v),
   whose conclusion is that the meet of two heads of kind value is right.

   Beyond the premises of that statement, both assume that the choices
   of the meet set [lift_variables_of_single_case]: where [meet_row_like]
   keeps a single case, it defines in its result the variables that the
   environment of that case defines. The compiler does not (FlambdaMeet.v).

   FlambdaMeetRowLikeProofs.v proves the statement on blocks, and
   FlambdaMeetClosuresSpec.v states the proposition on closures as
   [meet_row_like_for_closures_ok_statement]. Both proofs rest on
   [row_like_body_ok] (FlambdaMeetRowLikeProofs.v): [meet_row_like] is
   right if the meet of the products of two cases is, under conditions on
   the indexes and the map of the cases. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetStepsSpec FlambdaMeetEnvSpec FlambdaMeetScopesSpec
  FlambdaMeetProductsSpec FlambdaMeetHeadsSpec.
Import ListNotations.

(* The meet of the rows of two sets of blocks is right, for any
   value. *)
Definition meet_row_like_for_blocks_ok_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head) (v : value),
    join_scoped_envs_sound join ->
    define_again choices = false ->
    lift_variables_of_single_case choices = true ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    type_part_meet_ok blocks_type v
      (meet_row_like_for_blocks join choices mh).

(* The meet of the rows of two sets of closures is right, for any
   value. *)
Definition meet_row_like_for_closures_right : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head) (v : value),
    join_scoped_envs_sound join ->
    define_again choices = false ->
    lift_variables_of_single_case choices = true ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    type_part_meet_ok (create_closures Alloc_mode.Heap) v
      (meet_row_like_for_closures join choices mh).

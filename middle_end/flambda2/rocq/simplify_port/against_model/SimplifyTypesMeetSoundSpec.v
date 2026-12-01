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

(* WHAT A MEET THAT ANSWERS AS THE MODEL'S GIVES OF VALUES.

   Of ONE CALL of [T.meet] on inputs that the claims of a meet speak of
   ([meet_asked], SimplifyTypingEnvContractsSpec.v), from one premise
   that stays assumed: THAT CALL ANSWERS AS THE MODEL'S. Wherever
   it returns, for every reading of the environment given, the meet
   that the model proves ([meet_to_prove], rocq/types/meet/
   FlambdaMeetSpec.v: the n-way meet with three repairs), of a join
   [join] and at some fuel, answers [Bottom] where it does, and else
   the reading of the type and of the environment answered, for every
   such reading. The join is asked its contract
   ([join_scoped_envs_sound]); the model proves that its own join has
   it NOT (rocq/types/join/FlambdaJoinRepairSpec.v,
   [model_join_scoped_envs_not_sound_statement]).

   Given that: what the field [meet_bottom] says of that call; and the
   part of [meet_ok] that is of values, under fewer premises (no
   premise on a tag). PER CALL, not of every call as the fields are:
   the premise is known false at some calls (below; the head of
   SimplifyTypingEnvContractsSpec.v, 1 and 2), and a premise of every
   call would then give nothing at any. NOT the clauses of [meet_ok] on
   tags ([tags_of_blocks], [type_tags_of_blocks] of what is answered),
   which are of the same valuation and stay assumed.
   THE CLAUSES ON TAGS ARE NOT COVERED: NO THEOREM OF THE MODEL GIVES THEM.

   KNOWN FALSE OF THE COMPILER, THE PREMISE: where the step of
   [Get_tag] runs, the compiler's meet adds [blocks_with_these_tags]
   and [meet_to_prove] [immediate_or_blocks_with_these_tags]
   ([compiler_choices], [repaired_choices], rocq/types/meet/
   FlambdaMeet.v), so the answers differ. The model has a text of the
   n-way meet only; the compiler runs the binary one by default (the
   head of SimplifyTypingEnvContractsSpec.v, WHICH MEET). *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda2_types Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetSpec.
Import ListNotations.

(* THE PREMISE THAT STAYS ASSUMED, of one call. *)
Definition meet_agrees_with_model (R : readings) (join : join_scoped_envs)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (t1 t2 : flambda_type) : Prop :=
  if_returns (T.meet te ty1 ty2)
    (fun answer =>
       forall tenv : Typing_env.t,
         env_reads R te tenv ->
         exists fuel : nat,
           match answer with
           | SimplifyPort.decl.Or_bottom.Bottom =>
             meet_to_prove join fuel tenv t1 t2
             = Some FlambdaTypeGrammar.Or_bottom.Bottom
           | SimplifyPort.decl.Or_bottom.Ok (ty, te') =>
             forall (tenv' : Typing_env.t) (t : flambda_type),
               env_reads R te' tenv' ->
               type_reads R ty t ->
               meet_to_prove join fuel tenv t1 t2
               = Some (FlambdaTypeGrammar.Or_bottom.Ok (t, tenv'))
           end).

(* What [meet_bottom] says of one call. *)
Definition types_meet_bottom_sound_statement : Prop :=
  forall (R : readings) (join : join_scoped_envs) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (tenv : Typing_env.t) (t1 t2 : flambda_type),
    join_scoped_envs_sound join ->
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    meet_agrees_with_model R join te ty1 ty2 t1 t2 ->
    if_returns (T.meet te ty1 ty2)
      (fun answer =>
         answer = SimplifyPort.decl.Or_bottom.Bottom ->
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2)).

(* The part of [meet_ok] that is of values, of one call. *)
Definition types_meet_sound_statement : Prop :=
  forall (R : readings) (join : join_scoped_envs) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (tenv : Typing_env.t) (t1 t2 : flambda_type),
    join_scoped_envs_sound join ->
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    meet_agrees_with_model R join te ty1 ty2 t1 t2 ->
    if_returns (T.meet te ty1 ty2)
      (fun answer =>
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           env_reads R te' tenv' ->
           type_reads R ty t ->
           forall (statics : static_env) (valuation : env) (v : value),
             statics_valid statics ->
             typing_env_satisfied_strictly statics valuation tenv ->
             type_satisfied statics valuation v t1 ->
             type_satisfied statics valuation v t2 ->
             exists valuation' : env,
               extended_from tenv valuation valuation'
               /\ typing_env_satisfied_strictly statics valuation' tenv'
               /\ type_satisfied statics valuation' v t).

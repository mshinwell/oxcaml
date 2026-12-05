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

(* The statements of two theorems about one call of [T.meet] on inputs that
   the contracts of a meet speak of ([meet_asked],
   SimplifyTypingEnvContractsSpec.v): the environment and both types have
   readings, and [meet_inputs_well_formed] holds. README.md explains the
   terms reading, contract and model.

   Each theorem assumes [meet_agrees_with_model] of the call: it answers as
   [meet_to_prove] (rocq/types/meet/FlambdaMeetSpec.v), the model's n-way
   meet with three repairs, for a join [join]. Each also assumes that [join]
   has its contract [join_scoped_envs_sound]; the model's own join, at the
   settings of [model_join_scoped_envs_not_sound_statement]
   (rocq/types/join/FlambdaJoinRepairSpec.v), does not have it. The model
   has a text of the n-way meet only, and the compiler runs the binary meet
   by default (the head of SimplifyTypingEnvContractsSpec.v).

   From these premises, the theorems conclude, for the call, what two fields
   of [environments] (SimplifyTypingEnvContractsSpec.v) say:
   - [types_meet_bottom_sound_statement]: the field [meet_bottom];
   - [types_meet_sound_statement]: the field [meet_ok], without its clauses
     on tags. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From Simplify.decl Require Flambda2_types Or_bottom.
From SimplifyAgainstModel Require Import SimplifyTypingEnvContractsSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetSpec.
Import ListNotations.

(* If the call returns, for every reading [tenv] of [te] some fuel makes
   [meet_to_prove join] on [tenv], [t1] and [t2] give [Bottom] where the call
   does, and else every reading of the type and environment answered. *)
(* CR-someday mshinwell: This premise can fail at a call where the step on a
   [Get_tag] relation adds an equation: the compiler's meet gives the name
   [blocks_with_these_tags] where [meet_to_prove] gives it
   [immediate_or_blocks_with_these_tags] ([compiler_choices] and
   [repaired_choices], rocq/types/meet/FlambdaMeet.v). *)
(* CR-someday mshinwell: [meet_agrees_with_model] compares the call with the
   repaired meet. With either of two other compiler choices alone, the
   model's meet answers an ill-formed environment or a type with an unbound
   variable on an example ([example_rebind_statement],
   [example_unbound_statement], rocq/types/meet/FlambdaMeetChoicesSpec.v). *)
Definition meet_agrees_with_model (R : readings) (join : join_scoped_envs)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (t1 t2 : flambda_type) : Prop :=
  if_returns (T.meet te ty1 ty2)
    (fun answer =>
       forall tenv : Typing_env.t,
         env_reads R te tenv ->
         exists fuel : nat,
           match answer with
           | Simplify.decl.Or_bottom.Bottom =>
             meet_to_prove join fuel tenv t1 t2
             = Some FlambdaTypeGrammar.Or_bottom.Bottom
           | Simplify.decl.Or_bottom.Ok (ty, te') =>
             forall (tenv' : Typing_env.t) (t : flambda_type),
               env_reads R te' tenv' ->
               type_reads R ty t ->
               meet_to_prove join fuel tenv t1 t2
               = Some (FlambdaTypeGrammar.Or_bottom.Ok (t, tenv'))
           end).

(* The field [meet_bottom] of [environments], for one call. *)
Definition types_meet_bottom_sound_statement : Prop :=
  forall (R : readings) (join : join_scoped_envs) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (tenv : Typing_env.t) (t1 t2 : flambda_type),
    join_scoped_envs_sound join ->
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    meet_agrees_with_model R join te ty1 ty2 t1 t2 ->
    if_returns (T.meet te ty1 ty2)
      (fun answer =>
         answer = Simplify.decl.Or_bottom.Bottom ->
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2)).

(* The field [meet_ok] of [environments], for one call, without the clauses
   [tags_of_blocks] and [type_tags_of_blocks] in its premise and its
   conclusion. *)
Definition types_meet_sound_statement : Prop :=
  forall (R : readings) (join : join_scoped_envs) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (tenv : Typing_env.t) (t1 t2 : flambda_type),
    join_scoped_envs_sound join ->
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    meet_agrees_with_model R join te ty1 ty2 t1 t2 ->
    (* CR-someday mshinwell: The clauses on tags that this conclusion leaves
       out are given by no theorem of the model. *)
    if_returns (T.meet te ty1 ty2)
      (fun answer =>
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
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

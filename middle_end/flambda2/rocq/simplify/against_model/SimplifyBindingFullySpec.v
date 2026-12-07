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


(* The theorem here, proved in SimplifyBindingFullyProofs.v, is about
   [DA.add_variable], which binds the variable of a result before the body
   of its [Let]. It is a stronger form of [add_variable_starts_statement]
   (SimplifyBindingSpec.v), which follows from it. README.md explains the
   terms reading, contract, the accumulator and [typing_env_kept].

   The statements about a [Let] need one environment for the body that works
   for every list of outer places allowed by [outers_known]: each outer
   environment is well formed, and [tenv] binds every variable that it binds.
   Each place pairs its environment with a valuation. A start must strictly
   satisfy that environment and agree with the valuation on the variables
   that may occur in terms there ([within_all], FlambdaModelExitsSpec.v).

   If [DA.add_variable] returns, its accumulator has the same record of
   continuation uses as [dacc] ([cue_of]). It has a reading [tenv'] that
   keeps [tenv] and under which the variable may occur in terms. For this
   same [tenv'], [let_starts] holds with [good] and [good'] strengthened by
   every such list ([let_starts_all], SimplifyEnvironmentAfterSpec.v).

   The premises and the groups of contracts are those of
   [add_variable_starts_statement] (see the head comment of
   SimplifyBindingSpec.v); this file adds no contract. [good_valid],
   [type_tags_hold] and [good_kept_by_binding] are asked of [good] and
   [good'] only, not of the properties with a list of outer places. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Flambda2_types
  Flambda_kind Name Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyBindingSpec
  SimplifyExprReadingsSpec SimplifyEnvironmentAfterSpec.
Import ListNotations.

(* [d] is the defining expression of the [Let] that binds the variable, and
   [ty] the type that Simplify gives the variable, with the reading [ty_m];
   the kind of the [Let] is that of [ty_m]. *)
Definition add_variable_starts_fully_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      accumulator_reads R dacc tenv ->
      bound_variable_reads var_of x x_m ->
      type_reads R ty ty_m ->
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      binding_keeps R X dacc x ty ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns (Simplify.decl.Downwards_acc.add_variable dacc x ty)
        (fun dacc' =>
           cue_of X dacc' = cue_of X dacc
           /\ exists tenv' : Typing_env.t,
                accumulator_reads R dacc' tenv'
                /\ typing_env_kept tenv tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ let_starts_all good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv').

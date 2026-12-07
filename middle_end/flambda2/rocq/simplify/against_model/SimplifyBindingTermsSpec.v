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


(* The theorem here, proved in SimplifyBindingTermsProofs.v, is about
   [DA.add_variable] of Simplify, which binds the variable of a result.
   README.md explains the terms reading, contract, model, accumulator and
   Rocq text of Simplify. This file follows no file of the compiler.

   The statement is [add_variable_starts_fully_statement]
   (SimplifyBindingFullySpec.v) with one more conclusion, and that
   statement follows from it. It has the same readings, contracts and
   premises; this file declares no contract. If [DA.add_variable] returns
   an accumulator [dacc'], then [dacc'] has the record of the uses of
   continuations of [dacc] ([cue_of]). Some [tenv'] satisfies
   [accumulator_reads R dacc' tenv'] and keeps [tenv] ([typing_env_kept],
   FlambdaMeetKeepsSpec.v). Every simple that may occur in terms under
   [tenv] may occur in terms under [tenv'] ([terms_kept]), and so may
   [x_m], the reading of [x]; a simple may occur in terms under an
   environment that has it at the normal name mode. Last, [tenv'] satisfies
   [let_starts_all] (SimplifyEnvironmentAfterSpec.v).

   A [Let] needs [terms_kept]. The statements of the way down of a term say
   that what may occur in terms at its entry may occur in terms at each new
   use of a continuation. The body of a [Let] gives this from the entry of
   the body, and [terms_kept] carries it from the entry of the [Let] to the
   entry of the body. The premises are those of
   [add_variable_starts_statement] (SimplifyBindingSpec.v). *)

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
From SimplifyAgainstModel Require Export SimplifyBindingFullySpec.
Import ListNotations.

(* What may occur in terms under [tenv] may occur in terms under [tenv']:
   every simple that [tenv] has at the normal name mode, [tenv'] has at
   that mode. A constant may occur under every environment. *)
Definition terms_kept (tenv tenv' : Typing_env.t) : Prop :=
  forall s : simple,
    Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv' s = true.

(* The readings, contracts and premises are those of
   [add_variable_starts_fully_statement], word for word. The conclusion
   adds [terms_kept tenv tenv']. *)
Definition add_variable_keeps_terms_statement : Prop :=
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
                /\ terms_kept tenv tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ let_starts_all good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv').

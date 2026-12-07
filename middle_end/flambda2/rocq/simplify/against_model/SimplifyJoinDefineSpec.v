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

(* The theorem here, proved in SimplifyJoinDefineProofs.v, is about
   [DE.define_parameters] (env/Downwards_env.v), which defines the
   parameters of a continuation in a downwards environment. Join_points.v
   calls it where it makes the environment of a use of a continuation and
   the environment of its handler. The theorem holds for either value of
   the flag [extra]. README.md explains the terms reading, contract, model
   and Rocq text of Simplify. This file follows no file of the compiler.

   The readings [R], [X] and [J] are those of SimplifyReadingsSpec.v,
   SimplifyExprReadingsSpec.v and SimplifyJoinReadingsSpec.v. If the
   typing environment of [denv] has [tenv] as a reading and the function
   returns, then the typing environment of what it returns has a reading
   [tenv'] with [params_defined] below. That definition is what the
   contracts [definitions] (SimplifyBindingSpec.v) say of
   [TE.add_definition], for each parameter in turn.

   The theorem assumes five groups of contracts: [definitions], declared in
   SimplifyBindingSpec.v, [parameters], declared in
   SimplifyJoinContractsSpec.v, and [parameter_variables], [denv_texts] and
   [folds], declared in SimplifyJoinDefineContractsSpec.v. It assumes that
   the parameters have the readings [params], with the kinds and subkinds
   [kinds] ([params_read]), that [tenv] satisfies [typing_env_fits], that
   the variables [params] are distinct, and that [tenv] does not bind any
   of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Bound_parameters Downwards_env.
From SimplifyAgainstModel Require Export SimplifyBindingSpec
  SimplifyJoinContractsSpec SimplifyJoinDefineContractsSpec.
Import ListNotations.

(* [tenv'] keeps [tenv] ([typing_env_kept]). Its names, at whatever name
   mode, and its simples that may occur in terms are those of [tenv] and the
   parameters. Binding the parameters to values of the kinds [kinds] takes a
   valuation that satisfies [tenv] strictly to one that satisfies [tenv']
   strictly, and keeps [tags_of_blocks]: no name under a [Get_tag] relation
   holds an immediate. *)
Definition params_defined (tenv : Typing_env.t) (params : list variable)
    (kinds : list flambda_kind) (tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv tenv'
  /\ (forall n : name,
        Typing_env.mem None tenv' n = true <->
        (exists x : variable, In x params /\ n = Name_var x)
        \/ Typing_env.mem None tenv n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = true <->
        (exists x : variable, In x params /\ s = Var x)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv s
           = true)
  /\ forall (statics : static_env) (valuation valuation' : env)
       (vs : list value),
       typing_env_satisfied_strictly statics valuation tenv ->
       map kind_of_value vs = kinds ->
       bind_params params vs valuation = Some valuation' ->
       typing_env_satisfied_strictly statics valuation' tenv'
       /\ (tags_of_blocks valuation tenv -> tags_of_blocks valuation' tenv').

Definition define_parameters_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    definitions R (name_of J) (var_of J) kind_of ->
    parameters R X J ->
    parameter_variables J ->
    denv_texts X ->
    folds ->
    forall (extra : bool) (denv : Simplify.decl.Downwards_env.t)
      (params' : Simplify.decl.Bound_parameters.t) (tenv : Typing_env.t)
      (params : list variable) (kinds : list (flambda_kind * param_subkind)),
      env_reads R (denv_typing_env X denv) tenv ->
      params_read X J params' params kinds ->
      (* CR-someday mshinwell: These three premises leave out runs in which
         [tenv] does not satisfy [typing_env_fits], a parameter occurs twice
         in [params], or [tenv] already binds a parameter. On a bound name
         the compiler stops only where it checks its invariants
         (types/env/typing_env.ml 656 to 659, as SimplifyBindingSpec.v
         says). *)
      typing_env_fits tenv ->
      NoDup params ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
      if_returns
        (Simplify.decl.Downwards_env.define_parameters extra denv params')
        (fun denv' =>
           exists tenv' : Typing_env.t,
             env_reads R (denv_typing_env X denv') tenv'
             /\ params_defined tenv params (map fst kinds) tenv').

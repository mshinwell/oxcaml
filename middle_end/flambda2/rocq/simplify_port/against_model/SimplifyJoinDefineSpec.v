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

(* THE PARAMETERS OF A CONTINUATION, DEFINED IN AN ENVIRONMENT: the
   statement of [DE.define_parameters] of Simplify, for either value of
   its flag [extra] (its text: env/Downwards_env.v), which Join_points.v
   calls where it makes the environment of a use of a continuation and
   the environment of its handler.

   THE STATEMENT. Under the readings (SimplifyReadingsSpec.v,
   SimplifyExprReadingsSpec.v, SimplifyJoinReadingsSpec.v), the five
   groups of contracts that it shows and ALL THE PREMISES OF THE
   STATEMENT: if the typing environment of the downwards environment
   reads as [tenv], and the parameters as [params] and [kinds], then,
   IF THE FUNCTION RETURNS, the typing environment of what it returns
   reads as an environment [tenv'] of the model that has
   [params_defined]: [tenv'] keeps [tenv]; the names that it knows are
   those of [tenv] and the parameters; the simples that may occur in
   terms are those of [tenv] and the parameters; and a valuation that
   satisfies [tenv] strictly, with the parameters bound to values of
   their kinds, satisfies [tenv'] strictly, and if no name under a
   [Get_tag] relation of [tenv] held an immediate, none of [tenv']
   does.

   THE ENVIRONMENT [tenv'] IS NOT NAMED: it is not said to be the
   model's environment after its own definitions. What the statement
   says of it is what the claims about [TE.add_definition] say
   ([definitions], SimplifyBindingSpec.v), for each parameter in turn.

   WHAT NO CONTRACT COVERS IS A PREMISE THAT THE STATEMENT SHOWS: the
   environment fits; the parameters are distinct, and the environment
   knows none of them (the compiler stops on a variable that is bound
   only where it checks its invariants).

   REACH: reach not shown. The table of reach (a count outside this
   tree, version 8, 27 November 2026) has no row for this function.
   (No run of Simplify on a term is recorded in which the premises
   hold together. What was checked, on states that the tester built:
   selected projections of some premises, as they were observed
   there, one at a time; no premise that is over every fuel and
   state is validated by it.)

   NOT SAID: that the function returns. An empty stack of the
   variables defined by scope CAN make it stop: on the branch that is
   neither [extra] nor a lifted variable. With [extra], for a lifted
   variable, or for no parameter, the stack is not looked at. NOR AT
   WHICH KIND [tenv'] HAS EACH PARAMETER (the model's join asks that
   the source and a use have a name at one kind; no claim about
   [TE.add_definition] says the kind). Nothing is said of the other
   fields of the downwards environment, which are all that the flag
   changes. THE LIMITS of every theorem over the contracts are in the
   head of SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinDefineProofs.v. This file follows no
   file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameters Downwards_env.
From SimplifyPortAgainstModel Require Export SimplifyBindingSpec
  SimplifyJoinContractsSpec SimplifyJoinDefineContractsSpec.
Import ListNotations.

(* WHAT THE DEFINITIONS OF THE PARAMETERS MAKE OF AN ENVIRONMENT.
   [tenv'] keeps [tenv] ([typing_env_kept],
   rocq/types/meet/FlambdaMeetKeepsSpec.v). It knows, at any name mode,
   the names that [tenv] knows and the parameters, and no other. The
   simples that may occur in terms are those that could and the
   parameters. And a valuation that satisfies [tenv] strictly, with the
   parameters bound to values of the kinds [kinds], one for one
   ([bind_params], rocq/semantics/FlambdaSemanticsSpec.v), satisfies
   [tenv'] strictly; if no name under a [Get_tag] relation of [tenv]
   holds an immediate in the first, none of [tenv'] does in the
   second. *)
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
    forall (extra : bool) (denv : SimplifyPort.decl.Downwards_env.t)
      (params' : SimplifyPort.decl.Bound_parameters.t) (tenv : Typing_env.t)
      (params : list variable) (kinds : list (flambda_kind * param_subkind)),
      env_reads R (denv_typing_env X denv) tenv ->
      params_read X J params' params kinds ->
      typing_env_fits tenv ->
      NoDup params ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
      if_returns
        (SimplifyPort.decl.Downwards_env.define_parameters extra denv params')
        (fun denv' =>
           exists tenv' : Typing_env.t,
             env_reads R (denv_typing_env X denv') tenv'
             /\ params_defined tenv params (map fst kinds) tenv').

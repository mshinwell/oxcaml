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

(* Three lemmas about the model, for a [Let_cont] of the rules of
   FlambdaModelLetContExtraMaskedSpec.v where an extra parameter has the
   name of a variable that is bound already. README.md explains the terms
   model and starts. The proofs are in FlambdaModelLetContExtraAgainProofs.v.

   By a reading of the compiler's text for Simplify's [Let_cont], a
   variable that becomes an extra parameter for aliases can be in scope
   where the [Let_cont] starts: it comes in as an extra parameter under
   its own name, and its argument at every application is itself. The
   machine, entering the handler, then binds it again to the value that
   it has, and the handler of the term may use it.

   For each exit meeting its premises and each list of extra values that
   [passes] permits there, [exits_admit_masked] requires a start under
   the handler's environment with the parameters and extra parameters
   bound. It also requires [handler_reads_same]: binding the extra
   parameters leaves the lookup of every variable free in the handler
   unchanged. [starts_same_values_statement] and
   [starts_bound_again_statement] follow from the definition of [starts].
   [handler_reads_same_again_statement] gives [handler_reads_same] where
   each extra parameter free in the handler is bound to the value that it
   had; [handler_reads_same_new_statement] of that file is the case where
   none is free. [passes], which is given the variables of the start, can
   say that the value passed for such a parameter is the one it had there. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraMaskedSpec.
Import ListNotations.

(* ======================================================================== *)
(* Starts from other variables of the machine                               *)
(* ======================================================================== *)

(* A start under [tenv] from [vars] is a start from any [vars'] that gives
   the variables that may occur in terms the same values. *)
Definition starts_same_values_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars vars' valuation : env),
    (∀ y : variable,
      in_scope_in_terms tenv y -> lookup y vars' = lookup y vars) ->
    starts good tenv statics vars valuation ->
    starts good tenv statics vars' valuation.

(* So binding a variable again to the value that it has keeps a start. *)
Definition starts_bound_again_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env) (x : variable) (v : value),
    lookup x vars = Some v ->
    starts good tenv statics vars valuation ->
    starts good tenv statics ((x, v) :: vars) valuation.

(* ======================================================================== *)
(* The handler of the term with the extra parameters bound                  *)
(* ======================================================================== *)

(* [handler_reads_same] holds where each extra parameter that is free in
   the handler is bound to the value that it had. *)
Definition handler_reads_same_again_statement : Prop :=
  ∀ (extra : list variable) (extras : list value) (handler : expr)
    (handler_vars all_vars : env),
    bind_params extra extras handler_vars = Some all_vars ->
    (∀ z : variable,
      z ∈ extra ->
      var_free_in_expr z handler ->
      lookup z all_vars = lookup z handler_vars) ->
    handler_reads_same handler handler_vars all_vars.

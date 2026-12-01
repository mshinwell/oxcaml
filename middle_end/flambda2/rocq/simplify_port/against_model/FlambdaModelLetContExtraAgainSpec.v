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

(* THE ORIGIN OF THIS FILE. [starts_same_values_statement] and
   [starts_bound_again_statement] are written after no statement;
   they say of [starts] of FlambdaModelExitsSpec.v, a file of the same
   writer, what its definition gives at once.
   [handler_reads_same_again_statement] is
   [handler_reads_same_new_statement] of
   FlambdaModelLetContExtraMaskedSpec.v, a file of the same writer,
   with a weaker premise. No file of the compiler was read for this
   file. *)

(* AN EXTRA PARAMETER UNDER A VARIABLE THAT IS BOUND ALREADY: three
   lemmas for the user of the rules of
   FlambdaModelLetContExtraMaskedSpec.v, which this file requires;
   nothing of that file changes. This file names the model only. It
   is to be reviewed: the three statements.

   WHAT OF SIMPLIFY THEY ARE FOR. The writer of the theorems about
   Simplify's [Let_cont] read, in the text of the compiler, how the
   variables that become extra parameters for aliases are chosen, and
   told the writer of this file; THE WRITER OF THIS FILE
   READ NO LINE OF IT. By that reading such a variable can be one
   that is in scope where the [Let_cont] starts: it comes in as an
   extra parameter under its own name, and its argument at every
   application is itself. Then the environment of the handler has the
   variable already; the machine, entering the handler, binds it
   again, to the value that it has; and the handler of the term may
   read it. How often that happens is not said here.

   WHAT THE RULES ASK THERE, AND WHAT THESE LEMMAS GIVE. The rule of
   a [Let_cont] asks, at each entry, that a run starts under the
   environment of the handler from the variables with the parameters
   and the extra parameters bound, and that the handler of the term
   reads there the values that it reads with no extra parameter bound
   ([exits_admit_masked]).
   - A start is a start from any variables that give the variables in
     scope in terms the same values ([starts_same_values_statement]):
     so from the variables with one of them bound again to the value
     that it has ([starts_bound_again_statement]).
   - The handler reads the same where each extra parameter THAT IT
     READS is bound to the value that it had
     ([handler_reads_same_again_statement]); the lemma of
     FlambdaModelLetContExtraMaskedSpec.v is the case where it reads
     none.
   That the value passed for such an extra parameter is the value
   that the variable had where the [Let_cont] starts is for [passes]
   to say, at the variables of the start (the change (c) of that
   file).

   The proofs are in FlambdaModelLetContExtraAgainProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraMaskedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A start, from other variables of the machine                             *)
(* ======================================================================== *)

(* A start under an environment is one from any variables of the
   machine that give the variables that may occur in terms the values
   that they had. *)
Definition starts_same_values_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars vars' valuation : env),
    (∀ y : variable,
      in_scope_in_terms tenv y -> lookup y vars' = lookup y vars) ->
    starts good tenv statics vars valuation ->
    starts good tenv statics vars' valuation.

(* So it is one with a variable bound again to the value that it
   has. *)
Definition starts_bound_again_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env) (x : variable) (v : value),
    lookup x vars = Some v ->
    starts good tenv statics vars valuation ->
    starts good tenv statics ((x, v) :: vars) valuation.

(* ======================================================================== *)
(* What the handler of the term reads                                       *)
(* ======================================================================== *)

(* Where each extra parameter that is free in the handler is bound to
   the value that it had, the handler reads the same with the extra
   parameters bound. *)
Definition handler_reads_same_again_statement : Prop :=
  ∀ (extra : list variable) (extras : list value) (handler : expr)
    (handler_vars all_vars : env),
    bind_params extra extras handler_vars = Some all_vars ->
    (∀ z : variable,
      z ∈ extra ->
      var_free_in_expr z handler ->
      lookup z all_vars = lookup z handler_vars) ->
    handler_reads_same handler handler_vars all_vars.

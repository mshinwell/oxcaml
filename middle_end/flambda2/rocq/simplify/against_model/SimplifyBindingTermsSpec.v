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


(* THE BINDING OF THE VARIABLE OF A RESULT KEEPS WHAT MAY OCCUR IN
   TERMS: one more statement of [DA.add_variable] of Simplify. It is
   the statement of SimplifyBindingFullySpec.v
   ([add_variable_starts_fully_statement]) WITH ONE THING MORE IN ITS
   CONCLUSION, and that statement follows from it. It is proved
   (SimplifyBindingTermsProofs.v), under the premises of that
   statement AND NO OTHER, and with the groups of claims of that file
   AND NO OTHER: this file has no claim of its own.

   WHAT IS MORE. Of the ONE environment that the accumulator returned
   reads as: every simple that may occur in terms under the
   environment given may occur in terms under it ([terms_kept]: the
   environment has it at the normal name mode). The statement of
   SimplifyBindingFullySpec.v says that the environment keeps the one
   given ([typing_env_kept], which speaks of names at any mode) and
   that the variable of the binding may occur in terms; it does not
   say this of the simples that the environment given has.

   WHY. A statement of the way down of a term tells, of the
   environment of each new use of a continuation, that it keeps the
   environment at the entry and that what may occur in terms under
   that one may occur in terms under it. A [Let] has it of the uses of
   its body from the environment that the body is run under; so it
   needs the same from the environment given to that one. IT IS SAID
   OF THE SAME ENVIRONMENT as the other parts of the conclusion: so
   the statement is said again whole, and not as a statement of this
   part alone.

   WHICH STATEMENT TO TAKE. This one, where what may occur in terms
   is needed after the binding. It concludes all that
   [add_variable_starts_fully_statement] concludes.

   WHAT IT DOES NOT SAY: which environment of the model the
   accumulator reads as; that [DA.add_variable] returns.

   THE PREMISES are those of [add_variable_starts_fully_statement],
   which are those of [add_variable_starts_statement], word for word:
   see the head of SimplifyBindingSpec.v for each, and for what was
   observed of them on test calls.

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [equation_terms] of
   [environments] (coverage and conditions: the input environment, which
   fits, with its one variable in its own cache, the name and the type
   of the equation, and a faithful reading of the modes of the
   environment answered), which fails as specified in its entry
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   ON RUNS: reach not shown. By a count outside this tree (version 10 of
   the table of reach, row add_variable_starts), on runs of Simplify on
   the tree's test units the premises that it checks hold together on
   12021 of the 12473 calls of [DA.add_variable] that it checked (of
   15493; [type_fits] and [binding_keeps] in part). On the others the
   environment or the type does not read as one of the model's. It does
   not check [runs_typed] nor the three premises on the two properties.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda2_types
  Flambda_kind Name Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyBindingFullySpec.
Import ListNotations.

(* WHAT MAY OCCUR IN TERMS UNDER [tenv] MAY OCCUR IN TERMS UNDER
   [tenv']: every simple that [tenv] has at the normal name mode,
   [tenv'] has at that mode. (A constant may occur under every
   environment.) *)
Definition terms_kept (tenv tenv' : Typing_env.t) : Prop :=
  forall s : simple,
    Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv' s = true.

(* The readings, the groups of claims and the premises are those of
   [add_variable_starts_fully_statement], word for word. The
   conclusion has one part more, the third of the five that are said
   of the environment. *)
Definition add_variable_keeps_terms_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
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
      if_returns (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun dacc' =>
           cue_of X dacc' = cue_of X dacc
           /\ exists tenv' : Typing_env.t,
                accumulator_reads R dacc' tenv'
                /\ typing_env_kept tenv tenv'
                /\ terms_kept tenv tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ let_starts_all good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv').

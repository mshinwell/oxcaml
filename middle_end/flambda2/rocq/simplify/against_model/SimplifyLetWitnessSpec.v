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


(* This file holds four statements, proved in SimplifyLetWitnessProofs.v,
   which show that premises of the statements about the way down of a [Let]
   (SimplifyLetDownSpec.v) can hold. README.md explains the terms reading,
   model, Rocq text of Simplify and the way down.

   - [opening_of_a_let_statement]: the [Let] of [stored_variable] whose body
     applies a continuation to it is alpha-equivalent to that of
     [shown_variable], so the last part of [opening_reads] can hold where an
     opening shows a variable other than the one that the term binds.
   - [uses_read_reads_the_record_statement]: [uses_read]
     (SimplifyExprReadingsSpec.v) satisfies the premise on [uses_of] of the
     statements of the way down: under it, two accumulators with the same
     record of the uses of continuations ([cue_of]) have the same lists of
     uses of each continuation.
   - [after_a_let_statement]: from the empty typing environment
     [Typing_env.create], with [good_always] as [good] and [good'],
     [let_starts_all] holds of [one_variable_env] and the [Let] of its
     variable at the kind of values, for every defining expression; and
     [one_variable_env] keeps the empty environment ([typing_env_kept],
     [terms_kept]).
   - [kept_can_hold_statement]: [kept_always] satisfies the three premises on
     [kept] of [let_down_step_statement] and the three additional premises of
     [let_binary_down_step_statement].

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Continuation Downwards_acc.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaAlphaSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  SimplifyBindsWitnessSpec SimplifyLetDownSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The opening of a [Let]                                                *)
(* ======================================================================== *)

(* The variable that the term binds, and the one that the opening shows. *)
Definition stored_variable : variable := 1%positive.
Definition shown_variable : variable := 2%positive.

(* The body: the continuation [k] applied to the variable [x]. *)
Definition body_on (k : continuation) (x : variable) : expr :=
  Apply_cont
    {| ac_continuation := k; ac_args := [Var x]; ac_trap_action := None |}.

Definition opening_of_a_let_statement : Prop :=
  forall (kind : flambda_kind) (d : named) (k : continuation),
    FlambdaAlphaSpec.alpha_equivalent
      (Let stored_variable kind d (body_on k stored_variable))
      (Let shown_variable kind d (body_on k shown_variable)).

(* ======================================================================== *)
(* 2. The reading of the uses                                               *)
(* ======================================================================== *)

Definition uses_read_reads_the_record_statement : Prop :=
  forall (R : readings) (X : expr_readings) (dacc dacc' : DA.t),
    cue_of X dacc = cue_of X dacc' -> uses_kept (uses_read R X) dacc dacc'.

(* ======================================================================== *)
(* 3. An environment that follows a [Let] and keeps the one before          *)
(* ======================================================================== *)

(* [known_variable] and [one_variable_env] (SimplifyBindsWitnessSpec.v) are
   the variable 1 and the typing environment that defines it alone, at the
   kind of values and the normal name mode. *)
Definition after_a_let_statement : Prop :=
  forall d : named,
    let_starts_all good_always good_always Typing_env.create known_variable
      Value d one_variable_env
    /\ typing_env_kept Typing_env.create one_variable_env
    /\ terms_kept Typing_env.create one_variable_env.

(* ======================================================================== *)
(* 4. A relation that has the premises on [kept]                            *)
(* ======================================================================== *)

(* The relation that holds of every two accumulators. *)
Definition kept_always (dacc dacc' : DA.t) : Prop := True.

Definition kept_can_hold_statement : Prop :=
  forall X : expr_readings,
    kept_refl kept_always
    /\ kept_trans kept_always
    /\ kept_by_let_calls kept_always
    /\ kept_by_add_variable kept_always
    /\ kept_by_map_denv X kept_always
    /\ kept_by_merge_debuginfo kept_always.

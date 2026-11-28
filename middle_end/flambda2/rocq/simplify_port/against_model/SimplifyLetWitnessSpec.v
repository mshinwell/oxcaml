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


(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY: four statements that show
   that premises of the way down of a [Let] (SimplifyLetDownSpec.v) can
   hold. Two are about the model alone; one is about the reading of
   the uses of a continuation of this folder; one is about a relation
   between accumulators that holds of every two. NO THEOREM HERE
   SAYS ANYTHING OF WHAT A CALL OF THE COMPILER RETURNS. All four are
   proved (SimplifyLetWitnessProofs.v).

   WHAT IS WITNESSED.
   - THE OPENING OF A [Let] ([opening_of_a_let_statement]). The
     reading of a [Let] asks that the [Let] of the variable that the
     opening shows, with the body shown, is a variant of the term (the
     last part of [opening_reads]). Here: a [Let] that stores the
     variable 1, whose body applies a continuation to that variable,
     and the [Let] of the variable 2 with the body on the variable 2,
     are variants, for every kind, defining expression and
     continuation. So the premise can hold where the opening shows a
     variable that the term does not store.
   - THE HYPOTHESIS ON THE READING OF THE USES
     ([uses_read_reads_the_record_statement]). The statement of the
     way down takes any reading of the uses of a continuation that
     reads the record of the uses of the accumulator and nothing else
     of it. The reading [uses_read] of SimplifyExprReadingsSpec.v is
     one.
   - AN ENVIRONMENT THAT FOLLOWS A [Let] WITH EVERY LIST OF OUTER
     PLACES KEPT AND KEEPS THE ONE BEFORE, WITH WHAT MAY OCCUR IN
     TERMS ([after_a_let_statement]). Under the environment that
     knows nothing, with the property that every valuation has
     ([good_always]): the environment in which the one variable is
     defined, at the kind of values, follows the [Let] of that
     variable at that kind, for every defining expression, with
     every list of outer places kept that the environment that
     knows nothing knows ([let_starts_all], [outers_known] of
     FlambdaModelExitsSpec.v: not an arbitrary list; with the list
     of no place that is [let_starts]); it keeps the
     environment that knows nothing ([typing_env_kept]: it fits, and
     what fitted that one or was of a kind in it is so in this one);
     and what may occur in terms under that one may occur in terms
     under it ([terms_kept]: constants only).
   - THE PREMISES ON [kept] ([kept_can_hold_statement]). The two
     statements of the way down are of every relation [kept] between
     accumulators that is reflexive and transitive and that the calls
     named keep. The relation that holds of every two accumulators
     ([kept_always]) has the six premises. WITH IT THE PART OF THE
     CONCLUSION ON [kept] ASKS NOTHING MORE. The form of the way down
     still says, with any relation, what it says of the uses of each
     continuation ([uses_know], SimplifyExprFormsSpec.v). A relation
     that says something is for the statement of the top to give,
     with the proof that the calls keep it.

   WHAT THIS DOES NOT SHOW. That the premises on the calls hold (what
   [Expr.descr], [Let.pattern_match], [simplify_named] and the
   functions of the accumulator return): a test decides parts of them
   on the calls tried, and a premise that is of every fuel and every
   state is not proved by it. That an environment that Simplify
   builds after a [Let] fits: the third statement is of one
   environment, with no equation. NO JOINT INSTANCE OF ALL THE
   PREMISES OF THE WAY DOWN OF A [Let] HAS BEEN ESTABLISHED, here or
   by the tests.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Continuation Downwards_acc.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaAlphaSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  SimplifyBindsWitnessSpec SimplifyLetDownSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The opening of a [Let]                                                *)
(* ======================================================================== *)

(* The variable that the term stores, and the one that the opening
   shows. *)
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

(* [known_variable] and [one_variable_env] are those of
   SimplifyBindsWitnessSpec.v: the variable 1, and the environment in
   which it alone is defined, at the kind of values and the normal
   mode. *)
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

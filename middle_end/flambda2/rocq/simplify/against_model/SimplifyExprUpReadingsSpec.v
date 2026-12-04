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

(* This file defines readings for the theorems about the functions of
   Simplify on the way up, where Simplify rebuilds an expression. They give
   what an upwards accumulator says that each continuation has become, the
   free names that it records, and the model's term for a rebuilt term. It
   extends SimplifyExprReadingsSpec.v. README.md explains the terms reading,
   model and Rocq text of Simplify.

   The record [up_readings] holds two readings that Rocq cannot define, each
   a function: what the declared map of specialised continuations holds, and
   the variables of a [Name_occurrences.t].

   The lookups in the upwards environment use the readings [ua_text],
   [ue_text] and [cmap_find] of SimplifyExprReadingsSpec.v. The
   specialisation map comes from the downwards accumulator that [da_text]
   interprets. [uacc_answers] says that [after], of the type [answers] of
   FlambdaModelExitsSpec.v, is a reading of what an accumulator says of the
   exits, in two cases, [stays] and [unreachable]. [names_read],
   [uacc_names] and [rebuilt_reads] relate to the model the variables of a
   set of name occurrences, the free names of an accumulator, and a rebuilt
   term. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Upwards_acc
  Simplify.env.Upwards_env.
From Simplify.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Continuation Continuation_callsite_map Continuation_in_env
  Continuation_shortcut Name_occurrences Rebuilt_expr Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyExprReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record up_readings : Type := {
  (* The continuation, if any, that a map of specialised continuations
     holds for a continuation and a rewrite id. *)
  callsite_find :
    Simplify.decl.Continuation_callsite_map.t
      Simplify.decl.Continuation.t ->
    Simplify.decl.Continuation.t ->
    Simplify.decl.Apply_cont_rewrite_id.t ->
    option Simplify.decl.Continuation.t;
  (* The variables of the model in a set of name occurrences. The reading
     meant gives the variables with an occurrence at some name mode, those
     for which [Name_occurrences.greatest_name_mode_var] does not answer
     absent, each mapped by a single map of variables, the same for every
     set; it leaves out a variable whose count is zero at every name mode.
     No claim requires this reading. *)
  names_of :
    Simplify.decl.Name_occurrences.t -> list FlambdaModel.variable
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* The upwards environment of [uacc], as a record of the Rocq text, through
   [ua_text] and [ue_text]. *)
Definition ue_of (X : expr_readings) (uacc : Simplify.decl.Upwards_acc.t)
    : Simplify.env.Upwards_env.t :=
  ue_text X (Simplify.env.Upwards_acc.uenv (ua_text X uacc)).

(* What the upwards environment of [uacc] holds for [k]: [cont_in_env] gives
   what [k] has become, [shortcut_of] its shortcut and [rewrite_of] the
   rewrite of its arguments. *)
Definition cont_in_env (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    : option Simplify.decl.Continuation_in_env.t :=
  cmap_find X _ (Simplify.env.Upwards_env.continuations (ue_of X uacc)) k.

Definition shortcut_of (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    : option Simplify.decl.Continuation_shortcut.t :=
  cmap_find X _
    (Simplify.env.Upwards_env.continuation_shortcuts (ue_of X uacc)) k.

Definition rewrite_of (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    : option Simplify.decl.Apply_cont_rewrite.t :=
  cmap_find X _
    (Simplify.env.Upwards_env.apply_cont_rewrites (ue_of X uacc)) k.

(* The continuation, if any, to which the use [id] of [k] is specialised,
   in the specialisation map of the downwards accumulator from which [uacc]
   was made ([creation_dacc]). *)
Definition specialised_to (X : expr_readings) (U : up_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    : option Simplify.decl.Continuation.t :=
  callsite_find U
    (Simplify.env.Downwards_acc.specialization_map
       (da_text X (Simplify.env.Upwards_acc.creation_dacc
                     (ua_text X uacc))))
    k id.

(* [k] stays: the upwards environment holds no shortcut and no rewrite for
   it, and holds it as a continuation that is not inlinable or as a return
   or exception continuation of the unit or of a function. *)
Definition stays (X : expr_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_of X uacc k = None
  /\ match cont_in_env X uacc k with
     | Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Non_inlinable_non_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Toplevel_or_function_return_or_exn_continuation _) =>
       True
     | _ => False
     end.

(* [k] is unreachable: the upwards environment holds no shortcut and no
   rewrite for it, and holds it as [Invalid]. *)
Definition unreachable (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_of X uacc k = None
  /\ match cont_in_env X uacc k with
     | Some (Simplify.decl.Continuation_in_env.Invalid _) => True
     | _ => False
     end.

(* [after] is a reading of what [uacc] says of the exits: at an exit by a
   continuation that stays, [after] allows only that the rebuilt term leaves
   as the term does, with the same world; at an exit by an unreachable
   continuation, it allows only [Fails]. *)
(* CR-someday mshinwell: [uacc_answers] has no clause for a continuation
   with a shortcut or a rewrite of its arguments, or whose handler is to be
   inlined in place. *)
Definition uacc_answers (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : Simplify.decl.Continuation.t)
    (vars : FlambdaStateSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    (stays X uacc k ->
     (after vars w o <-> o = FlambdaModelExitsSpec.Leaves w))
    /\ (unreachable X uacc k ->
        (after vars w o <-> o = FlambdaModelExitsSpec.Fails)).

(* The variables that [names_of] gives for [no] are those of [names], up to
   order and repetition. *)
Definition names_read (U : up_readings)
    (no : Simplify.decl.Name_occurrences.t)
    (names : list FlambdaModel.variable) : Prop :=
  forall x : FlambdaModel.variable, In x (names_of U no) <-> In x names.

(* [names_read] holds of the name occurrences of [uacc] and [names]. Those
   occurrences are the free names of what [uacc] has rebuilt so far. *)
Definition uacc_names (X : expr_readings) (U : up_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (names : list FlambdaModel.variable) : Prop :=
  names_read U (Simplify.env.Upwards_acc.name_occurrences (ua_text X uacc))
    names.

(* [rebuilt_of] gives the model's term [e] for the rebuilt term [re]. *)
Definition rebuilt_reads (X : expr_readings)
    (re : Simplify.decl.Rebuilt_expr.t) (e : FlambdaModel.expr) : Prop :=
  rebuilt_of X re = Some e.

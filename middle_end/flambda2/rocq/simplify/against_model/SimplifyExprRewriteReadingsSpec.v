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


(* This file defines readings of a shortcut and of a rewrite of the
   arguments of a continuation, for the theorems of the way up of an
   [Apply_cont] that follows a shortcut or drops arguments. It extends
   SimplifyExprUpReadingsSpec.v. README.md explains the terms reading,
   model, Rocq text of Simplify and the way up.

   The record [rewrite_readings] gives, as functions, what Rocq cannot
   define: the records of the Rocq texts (Continuation_shortcut.v,
   Apply_cont_rewrite.v) of the compiler's shortcuts and rewrites, and the
   model's variables for the parameters of a handler.

   A shortcut has a reading as its parameters and the one [Apply_cont]
   that it records, the form of [forwarded_keeping] (FlambdaForwardSpec.v).
   A rewrite has a reading as a mask: one bit per original parameter, true
   to keep it and false to drop it. This is the form of mask ([masks],
   FlambdaUnusedParamsSpec.v) used by [params_dropped]
   (FlambdaModelParamsDroppedSpec.v). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaExitWorldSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Continuation_shortcut Simplify.Apply_cont_rewrite.
From Simplify.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Bound_parameters Continuation Continuation_in_env Continuation_shortcut
  Or_invalid Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyExprUpReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record rewrite_readings : Type := {
  (* [cs_text] gives the Rocq record for a declared shortcut. *)
  cs_text :
    Simplify.decl.Continuation_shortcut.t ->
    Simplify.Continuation_shortcut.t;
  (* [acr_text] gives the Rocq record for a declared rewrite. *)
  acr_text :
    Simplify.decl.Apply_cont_rewrite.t -> Simplify.Apply_cont_rewrite.t;
  (* The model's variables for the parameters of a handler, or [None] if
     they have no reading. *)
  params_of :
    Simplify.decl.Bound_parameters.t -> option (list FlambdaIdentifiers.variable);
  (* [rid_find] gives the entry of a map for a use identifier, or [None] if
     there is no entry. *)
  rid_find :
    forall A : Type,
      Simplify.decl.Apply_cont_rewrite_id.Map.t A ->
      Simplify.decl.Apply_cont_rewrite_id.t -> option A
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* [sc] has a reading as the [params] and the [Apply_cont] [target], with no
   trap action, that it records. [apply] (Continuation_shortcut.v) puts the
   arguments of an application for the parameters in those of [target]. *)
Definition shortcut_reads (R : readings) (X : expr_readings)
    (W : rewrite_readings) (sc : Simplify.decl.Continuation_shortcut.t)
    (params : list FlambdaIdentifiers.variable) (target : FlambdaApplyContExpr.apply_cont)
    : Prop :=
  let t := cs_text W sc in
  params_of W (Simplify.Continuation_shortcut.params t) = Some params
  /\ cont_of X (Simplify.Continuation_shortcut.continuation t)
     = FlambdaApplyContExpr.ac_continuation target
  /\ Forall2 (simple_reads R) (Simplify.Continuation_shortcut.args t)
       (FlambdaApplyContExpr.ac_args target)
  /\ FlambdaApplyContExpr.ac_trap_action target = None.

(* The upwards environment of [uacc] has for [k] a shortcut with the
   reading [params] and [target]. *)
Definition shortcut_to (R : readings) (X : expr_readings)
    (W : rewrite_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    (params : list FlambdaIdentifiers.variable) (target : FlambdaApplyContExpr.apply_cont)
    : Prop :=
  exists sc : Simplify.decl.Continuation_shortcut.t,
    shortcut_of X uacc k = Some sc /\ shortcut_reads R X W sc params target.

(* The usage list of extra parameters is empty. Each use has no entry for
   extra arguments or has [Ok []]. The mask pairs each [Used] entry with
   [true] and each [Unused] entry with [false], in order. *)
Definition rewrite_reads (W : rewrite_readings)
    (rw : Simplify.decl.Apply_cont_rewrite.t) (mask : list bool) : Prop :=
  let t := acr_text W rw in
  (* CR-someday mshinwell: This mask excludes extra parameter uses,
     invalid or nonempty extra-argument entries, and original parameters
     used as invariants. *)
  Simplify.Apply_cont_rewrite.extra_params_usage t = []
  /\ (forall id : Simplify.decl.Apply_cont_rewrite_id.t,
        rid_find W _ (Simplify.Apply_cont_rewrite.extra_args t) id = None
        \/ rid_find W _ (Simplify.Apply_cont_rewrite.extra_args t) id
            = Some (Simplify.decl.Or_invalid.Ok []))
  /\ Forall2
       (fun u b =>
          (u = Simplify.Apply_cont_rewrite.Used /\ b = true)
          \/ (u = Simplify.Apply_cont_rewrite.Unused /\ b = false))
       (Simplify.Apply_cont_rewrite.original_params_usage t) mask.

(* The upwards environment of [uacc] has for [k] a rewrite with the
   reading [mask]. *)
Definition rewrite_mask (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) (mask : list bool) : Prop :=
  exists rw : Simplify.decl.Apply_cont_rewrite.t,
    rewrite_of X uacc k = Some rw /\ rewrite_reads W rw mask.

(* [k] keeps the arguments selected by [mask]: it has no shortcut, it has
   a rewrite with the reading [mask], and it is not inlinable or is a
   return or exception continuation. *)
Definition stays_dropping (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) (mask : list bool) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_mask X W uacc k mask
  /\ match cont_in_env X uacc k with
     | Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Non_inlinable_non_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Toplevel_or_function_return_or_exn_continuation _) =>
       True
     | _ => False
     end.

(* [k] is unreachable ([Invalid]), with no shortcut and a rewrite with
   the reading [mask]. *)
Definition unreachable_dropping (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) (mask : list bool) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_mask X W uacc k mask
  /\ match cont_in_env X uacc k with
     | Some (Simplify.decl.Continuation_in_env.Invalid _) => True
     | _ => False
     end.

(* For each exit world [w] at [cont_of X k], [after] admits exactly
   [Leaves w] if [stays_dropping] holds for [mask], and exactly [Fails] if
   [unreachable_dropping] holds for [mask]. *)
Definition uacc_answers_dropping (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) (mask : list bool)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (vars : FlambdaSemanticsStateSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    (stays_dropping X W uacc k mask ->
     (after vars w o <-> o = FlambdaModelExitsSpec.Leaves w))
    /\ (unreachable_dropping X W uacc k mask ->
        (after vars w o <-> o = FlambdaModelExitsSpec.Fails)).

(* In [uacc], every continuation [k] for which [cont_of X k] is the
   continuation of [target] is not inlinable, or is a return or exception
   continuation. *)
Definition target_stays (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (target : FlambdaApplyContExpr.apply_cont) : Prop :=
  forall k : Simplify.decl.Continuation.t,
    cont_of X k = FlambdaApplyContExpr.ac_continuation target ->
    match cont_in_env X uacc k with
    | Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity _)
    | Some (Simplify.decl.Continuation_in_env
              .Non_inlinable_non_zero_arity _)
    | Some (Simplify.decl.Continuation_in_env
              .Toplevel_or_function_return_or_exn_continuation _) =>
      True
    | _ => False
    end.

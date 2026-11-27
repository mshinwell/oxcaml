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


(* THE READINGS OF A SHORTCUT AND OF A REWRITE, for the units of the way
   up of an [Apply_cont] that follow a shortcut or drop arguments. They
   continue SimplifyExprUpReadingsSpec.v and change nothing of it.

   1. THE RECORD [rewrite_readings] holds what Rocq cannot define: the
      declared shortcut and rewrite of a continuation as the records of
      their Rocq texts (Continuation_shortcut.v, Apply_cont_rewrite.v),
      and the declared parameters of a handler as the model's variables.
      Each field is a FUNCTION.
   2. DEFINED: a shortcut reads as the parameters and the one
      [Apply_cont] that it records, the form of the
      model's FlambdaForwardSpec.forwarded_keeping; a rewrite reads as a
      MASK of the parameters (FlambdaUnusedParamsSpec.masks), the form
      of the model's params_dropped.

   WHAT IS READ. A rewrite reads only where it drops parameters and adds
   none: it has no extra parameter, and no parameter is used as an
   invariant (Simplify puts the arguments of those first, which is not
   a mask). A shortcut reads with its parameters, its continuation and
   its arguments: a reading of the recorded data, not a proof that the
   handler was rebuilt to that application. Neither says what the
   rebuilt term does at an exit:
   that is for the theorems of the units that use them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Continuation_shortcut SimplifyPort.Apply_cont_rewrite.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Bound_parameters Continuation Continuation_in_env Continuation_shortcut
  Or_invalid Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprUpReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record rewrite_readings : Type := {
  (* A shortcut of the compiler, as the record of its text. If it is
     read wrongly, the claim that the declared functions on shortcuts
     run as their texts is false. *)
  cs_text :
    SimplifyPort.decl.Continuation_shortcut.t ->
    SimplifyPort.Continuation_shortcut.t;
  (* A rewrite of the arguments of a continuation, as the record of its
     text. The same. *)
  acr_text :
    SimplifyPort.decl.Apply_cont_rewrite.t -> SimplifyPort.Apply_cont_rewrite.t;
  (* The parameters of a handler, as the model's variables, if they
     read. If none read, no shortcut reads. *)
  params_of :
    SimplifyPort.decl.Bound_parameters.t -> option (list FlambdaModel.variable);
  (* What a map of the uses of a continuation holds for a use, if
     anything. If it is read wrongly, the claims of its [find] are
     false. *)
  rid_find :
    forall A : Type,
      SimplifyPort.decl.Apply_cont_rewrite_id.Map.t A ->
      SimplifyPort.decl.Apply_cont_rewrite_id.t -> option A
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* A shortcut reads as the parameters [params] and the [Apply_cont]
   [target], without a trap action, that it records (not that the
   handler only applies [target]): Simplify puts the arguments of an
   application for the parameters in the arguments of [target]
   (Continuation_shortcut.v, [apply]). *)
Definition shortcut_reads (R : readings) (X : expr_readings)
    (W : rewrite_readings) (sc : SimplifyPort.decl.Continuation_shortcut.t)
    (params : list FlambdaModel.variable) (target : FlambdaModel.apply_cont)
    : Prop :=
  let t := cs_text W sc in
  params_of W (SimplifyPort.Continuation_shortcut.params t) = Some params
  /\ cont_of X (SimplifyPort.Continuation_shortcut.continuation t)
     = FlambdaModel.ac_continuation target
  /\ Forall2 (simple_reads R) (SimplifyPort.Continuation_shortcut.args t)
       (FlambdaModel.ac_args target)
  /\ FlambdaModel.ac_trap_action target = None.

(* The upwards environment has for [k] a shortcut that reads so. *)
Definition shortcut_to (R : readings) (X : expr_readings)
    (W : rewrite_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t)
    (params : list FlambdaModel.variable) (target : FlambdaModel.apply_cont)
    : Prop :=
  exists sc : SimplifyPort.decl.Continuation_shortcut.t,
    shortcut_of X uacc k = Some sc /\ shortcut_reads R X W sc params target.

(* A rewrite reads as the mask [mask]: no extra parameter, no extra
   argument for a use but none (none recorded, or the empty list), and
   each original parameter is used (kept, [true]) or unused (dropped,
   [false]). *)
Definition rewrite_reads (W : rewrite_readings)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t) (mask : list bool) : Prop :=
  let t := acr_text W rw in
  SimplifyPort.Apply_cont_rewrite.extra_params_usage t = []
  /\ (forall id : SimplifyPort.decl.Apply_cont_rewrite_id.t,
        rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args t) id = None
        \/ rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args t) id
            = Some (SimplifyPort.decl.Or_invalid.Ok []))
  /\ Forall2
       (fun u b =>
          (u = SimplifyPort.Apply_cont_rewrite.Used /\ b = true)
          \/ (u = SimplifyPort.Apply_cont_rewrite.Unused /\ b = false))
       (SimplifyPort.Apply_cont_rewrite.original_params_usage t) mask.

(* The upwards environment has for [k] a rewrite that reads as [mask]. *)
Definition rewrite_mask (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) (mask : list bool) : Prop :=
  exists rw : SimplifyPort.decl.Apply_cont_rewrite.t,
    rewrite_of X uacc k = Some rw /\ rewrite_reads W rw mask.

(* [k] stays with its arguments dropped: no shortcut, a rewrite that
   reads as [mask], and it is not inlinable, or a return or exception
   continuation. *)
Definition stays_dropping (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) (mask : list bool) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_mask X W uacc k mask
  /\ match cont_in_env X uacc k with
     | Some (SimplifyPort.decl.Continuation_in_env.Non_inlinable_zero_arity _)
     | Some (SimplifyPort.decl.Continuation_in_env
               .Non_inlinable_non_zero_arity _)
     | Some (SimplifyPort.decl.Continuation_in_env
               .Toplevel_or_function_return_or_exn_continuation _) =>
       True
     | _ => False
     end.

(* [k] is unreachable, with a rewrite that reads as [mask]. *)
Definition unreachable_dropping (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) (mask : list bool) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_mask X W uacc k mask
  /\ match cont_in_env X uacc k with
     | Some (SimplifyPort.decl.Continuation_in_env.Invalid _) => True
     | _ => False
     end.

(* THE ACCUMULATOR READS AS [answers_dropping k (Some mask) after]
   (FlambdaModelExitsSpec.v) at the exits by [k], where [k] has a
   rewrite that reads as [mask]: [after] permits, of an exit by [k] with
   the values kept, only that the rebuilt term leaves so if [k] stays,
   and only [Fails] if it is unreachable. A reading, not a proof that
   [k] is unreachable. *)
Definition uacc_answers_dropping (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) (mask : list bool)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (vars : FlambdaSemanticsSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    (stays_dropping X W uacc k mask ->
     (after vars w o <-> o = FlambdaModelExitsSpec.Leaves w))
    /\ (unreachable_dropping X W uacc k mask ->
        (after vars w o <-> o = FlambdaModelExitsSpec.Fails)).

(* The continuation of [target] stays where it is applied: every
   continuation of the compiler that reads as it is not inlinable, or is
   a return or exception continuation. *)
Definition target_stays (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (target : FlambdaModel.apply_cont) : Prop :=
  forall k : SimplifyPort.decl.Continuation.t,
    cont_of X k = FlambdaModel.ac_continuation target ->
    match cont_in_env X uacc k with
    | Some (SimplifyPort.decl.Continuation_in_env.Non_inlinable_zero_arity _)
    | Some (SimplifyPort.decl.Continuation_in_env
              .Non_inlinable_non_zero_arity _)
    | Some (SimplifyPort.decl.Continuation_in_env
              .Toplevel_or_function_return_or_exn_continuation _) =>
      True
    | _ => False
    end.

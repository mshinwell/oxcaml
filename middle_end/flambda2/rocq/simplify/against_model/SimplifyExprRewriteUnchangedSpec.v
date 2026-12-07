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

(* CR mshinwell: one definition of this file writes out the test of a
   function of the compiler: [rewrite_does_nothing] says that every
   original parameter is [Used] and every extra parameter [Unused], the
   test of [Apply_cont_rewrite.does_nothing]
   (middle_end/flambda2/simplify/apply_cont_rewrite.ml, lines 61 to 67),
   as a reading of these proofs, not as a transcription of that
   function. [stays_unchanged] follows the [stays]
   (SimplifyExprUpReadingsSpec.v). PROVENANCE.md has the row. This file
   has the MIT header of an original file: are more credits owed? *)

(* Two theorems, proved in SimplifyExprRewriteUnchangedProofs.v, about a
   continuation whose rewrite changes nothing: every original parameter is
   used and every extra parameter is unused. README.md explains the terms
   reading, contract, Rocq text of Simplify, [if_returns] and answers.

   At an [Apply] that Simplify keeps, the return continuation often has
   such a rewrite with extra parameters. Then neither [stays], which asks
   for no rewrite, nor [stays_dropping], which asks for no extra parameter,
   holds of it, and [uacc_relates] (SimplifyExprUpRelationSpec.v) gives
   nothing for it. Where [does_nothing] returns [true],
   [rewrite_fixed_arity_continuation0] (Expr_builder.v) checks the arity
   and, if it matches, takes the branch for no rewrite.

   [uacc_relates_unchanged] is [uacc_relates] with a case for the
   continuations that satisfy [stays_unchanged], so the theorems that take
   [uacc_relates] as a premise apply under it. Its [after] says, for each
   exit of the term, how the rebuilt term may end. The statements of the
   two theorems are [does_nothing_of_unchanged_statement] and
   [relates_kept_at_unchanged_statement]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaExitWorldSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Apply_cont_rewrite.
From Simplify.decl Require Apply_cont_rewrite Continuation
  Continuation_in_env Upwards_acc List.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprUpRelationSpec
  SimplifySwitchKeptContractsSpec.
Import ListNotations.

(* The rewrite [rw], as its Rocq record under [W], changes nothing: every
   original parameter is [Used] and every extra parameter [Unused]. This is
   the test of [does_nothing] (Apply_cont_rewrite.v, lines 102 to 119). *)
Definition rewrite_does_nothing (W : rewrite_readings)
    (rw : Simplify.decl.Apply_cont_rewrite.t) : Prop :=
  let t := acr_text W rw in
  Forall (fun u => u = Simplify.Apply_cont_rewrite.Used)
    (Simplify.Apply_cont_rewrite.original_params_usage t)
  /\ Forall (fun u => u = Simplify.Apply_cont_rewrite.Unused)
       (Simplify.Apply_cont_rewrite.extra_params_usage t).

(* [k] stays unchanged: as [stays] (SimplifyExprUpReadingsSpec.v), but with
   a rewrite that changes nothing in place of no rewrite. *)
Definition stays_unchanged (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) : Prop :=
  shortcut_of X uacc k = None
  /\ (exists rw : Simplify.decl.Apply_cont_rewrite.t,
        rewrite_of X uacc k = Some rw /\ rewrite_does_nothing W rw)
  /\ match cont_in_env X uacc k with
     | Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Non_inlinable_non_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Toplevel_or_function_return_or_exn_continuation _) =>
       True
     | _ => False
     end.

(* At an exit by a continuation that stays unchanged, [after] is as in the
   case of [stays] of [uacc_relates]: where the handler accepts the values
   of the exit, [after] permits only that the rebuilt term leaves as the
   term does; where it does not, [after] permits every ending. *)
Definition relates_unchanged (X : expr_readings) (W : rewrite_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : Simplify.decl.Continuation.t)
    (vars : FlambdaSemanticsStateSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    stays_unchanged X W uacc k ->
    (after vars w o
     <-> (FlambdaModelExitsSpec.accepts
            (handler_metadata_of (handler_of k)) w ->
          o = FlambdaModelExitsSpec.Leaves w)).

(* [uacc_relates] and the case [relates_unchanged]. *)
Definition uacc_relates_unchanged (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  uacc_relates R X U W I handler_of uacc after
  /\ relates_unchanged X W handler_of uacc after.

(* A claim on [List.for_all], a premise of the first theorem: if [p] can
   return only [true] on each element of [l], then [List.for_all p l] can
   return only [true]. *)
Definition list_for_all_true : Prop :=
  forall (A : Type) (p : A -> M bool) (l : list A),
    (forall x : A, In x l -> if_returns (p x) (fun b => b = true)) ->
    if_returns (Simplify.decl.List.for_all p l) (fun b => b = true).

(* Under the contracts [kepts] (SimplifySwitchKeptContractsSpec.v) and
   [list_for_all_true], if [Apply_cont_rewrite.does_nothing] returns on a
   rewrite that changes nothing, it returns [true]. *)
Definition does_nothing_of_unchanged_statement : Prop :=
  forall W : rewrite_readings,
    kepts W ->
    list_for_all_true ->
    forall rw : Simplify.decl.Apply_cont_rewrite.t,
      rewrite_does_nothing W rw ->
      if_returns (Simplify.decl.Apply_cont_rewrite.does_nothing rw)
        (fun b => b = true).

(* Under [uacc_relates_unchanged], at the exits by a continuation that
   stays unchanged, [after] agrees with [answers_kept_at] with no mask, for
   any choice of [after'] on the other exits. *)
Definition relates_kept_at_unchanged_statement : Prop :=
  forall R X U W I handler_of uacc after k
    (after' : FlambdaModelExitsSpec.answers),
    uacc_relates_unchanged R X U W I handler_of uacc after ->
    stays_unchanged X W uacc k ->
    forall vars w o,
      FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
      (after vars w o
       <-> FlambdaModelExitsSpec.answers_kept_at (cont_of X k)
             (handler_metadata_of (handler_of k)) None after' vars w o).

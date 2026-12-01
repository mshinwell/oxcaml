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
   function. [stays_unchanged] follows the landed [stays]
   (SimplifyExprUpReadingsSpec.v). PROVENANCE.md has the row. This file
   has the MIT header of an original file: are more credits owed? *)

(* A REWRITE THAT CHANGES NOTHING: every original parameter used, every
   extra parameter unused. A PROPOSAL OF FORM, for the Apply writer and
   the Apply-expression writer: definitions and two statements, no
   proof yet.

   WHY. At a kept [Apply], the return continuation often has such a
   rewrite (extra parameters, all unused; entries of [extra_args] that
   are not [Ok []]). The landed reading [rewrite_reads]
   (SimplifyExprRewriteReadingsSpec.v) asks no extra parameter, so
   [stays_dropping] holds at no mask there, and [stays] asks no
   rewrite: [uacc_relates] (SimplifyExprUpRelationSpec.v) says nothing
   of such a continuation (its case ANYTHING ELSE). Yet the text treats
   it as one with no rewrite: [rewrite_fixed_arity_continuation0]
   (Expr_builder.v), where [Apply_cont_rewrite.does_nothing] answers
   [true], checks the arity and takes the branch of no rewrite
   ([shortcut_this_continuation_if_possible]); the arguments of the call
   are the original ones, and no extra argument is added.

   1. THE READING ([rewrite_does_nothing]): of the text of the rewrite,
      every original parameter [Used] and every extra parameter
      [Unused]; nothing is asked of [extra_args]. It is the test of
      [does_nothing] (Apply_cont_rewrite.v 102 to 119), read.
   2. THE CONTINUATION STAYS UNCHANGED ([stays_unchanged]): as [stays]
      (SimplifyExprUpReadingsSpec.v), but with a rewrite that reads so
      in the place of no rewrite.
   3. WHAT THE RELATION MUST GIVE THERE ([relates_unchanged]): what its
      case [k] STAYS gives: where the handler accepts the values of the
      exit, [after] permits only that the rebuilt term leaves as the
      term does; where it does not, every ending. THE LEAST ADDITION: a
      relation [uacc_relates_unchanged], the landed [uacc_relates] AND
      that case; the landed relation is not changed.

   THE STATEMENTS. (a) Of the reading: under the landed claim that
   [does_nothing] runs as its text ([kepts], SimplifySwitchKept-
   ContractsSpec.v) and a claim on [List.for_all] (that it answers
   [true] where its function answers [true] on each element, the
   converse of the landed [list_for_all]), [does_nothing] answers
   [true] on a rewrite that reads so. (b) The bridge for the unit of
   the [Let_cont], as the landed [relates_kept_at_statement]: under
   [uacc_relates_unchanged], at a continuation that stays unchanged,
   [after] says at its exits what the model's [answers_kept_at] with no
   mask says.

   WHAT CHANGES. No landed statement changes: every landed one takes
   [uacc_relates] as a premise (the bridges of
   SimplifyExprUpRelationSpec.v and SimplifyExprUpRelationRwSpec.v,
   SimplifySwitchKeptSpec.v), and [uacc_relates_unchanged] gives it.
   A statement that GIVES the relation (the top; the way down of a
   [Let_cont], which makes the relation for the body) must give the new
   case too, and a way up that uses it (a kept [Apply]) gains the case
   of a return continuation that stays unchanged. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Apply_cont_rewrite.
From SimplifyPort.decl Require Apply_cont_rewrite Continuation
  Continuation_in_env Upwards_acc List.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprUpRelationSpec
  SimplifySwitchKeptContractsSpec.
Import ListNotations.

(* 1. A rewrite that changes nothing. *)
Definition rewrite_does_nothing (W : rewrite_readings)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t) : Prop :=
  let t := acr_text W rw in
  Forall (fun u => u = SimplifyPort.Apply_cont_rewrite.Used)
    (SimplifyPort.Apply_cont_rewrite.original_params_usage t)
  /\ Forall (fun u => u = SimplifyPort.Apply_cont_rewrite.Unused)
       (SimplifyPort.Apply_cont_rewrite.extra_params_usage t).

(* 2. [k] stays, with a rewrite that changes nothing. *)
Definition stays_unchanged (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) : Prop :=
  shortcut_of X uacc k = None
  /\ (exists rw : SimplifyPort.decl.Apply_cont_rewrite.t,
        rewrite_of X uacc k = Some rw /\ rewrite_does_nothing W rw)
  /\ match cont_in_env X uacc k with
     | Some (SimplifyPort.decl.Continuation_in_env.Non_inlinable_zero_arity _)
     | Some (SimplifyPort.decl.Continuation_in_env
               .Non_inlinable_non_zero_arity _)
     | Some (SimplifyPort.decl.Continuation_in_env
               .Toplevel_or_function_return_or_exn_continuation _) =>
       True
     | _ => False
     end.

(* 3. What the relation gives there: the case [k] STAYS. *)
Definition relates_unchanged (X : expr_readings) (W : rewrite_readings)
    (handler_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.continuation_handler)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : SimplifyPort.decl.Continuation.t)
    (vars : FlambdaSemanticsSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    stays_unchanged X W uacc k ->
    (after vars w o
     <-> (FlambdaModelExitsSpec.accepts
            (handler_metadata_of (handler_of k)) w ->
          o = FlambdaModelExitsSpec.Leaves w)).

(* The landed relation and that case. *)
Definition uacc_relates_unchanged (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (handler_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.continuation_handler)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  uacc_relates R X U W I handler_of uacc after
  /\ relates_unchanged X W handler_of uacc after.

(* The claim on [List.for_all] that (a) takes. *)
Definition list_for_all_true : Prop :=
  forall (A : Type) (p : A -> M bool) (l : list A),
    (forall x : A, In x l -> if_returns (p x) (fun b => b = true)) ->
    if_returns (SimplifyPort.decl.List.for_all p l) (fun b => b = true).

(* (a) [does_nothing] answers [true] on a rewrite that reads so. *)
Definition does_nothing_of_unchanged_statement : Prop :=
  forall W : rewrite_readings,
    kepts W ->
    list_for_all_true ->
    forall rw : SimplifyPort.decl.Apply_cont_rewrite.t,
      rewrite_does_nothing W rw ->
      if_returns (SimplifyPort.decl.Apply_cont_rewrite.does_nothing rw)
        (fun b => b = true).

(* (b) The bridge for the unit of the [Let_cont]. *)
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

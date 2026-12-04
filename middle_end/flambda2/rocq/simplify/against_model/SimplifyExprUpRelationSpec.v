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


(* This file defines [uacc_relates], a relation between an upwards
   accumulator and answers [after] (FlambdaModelExitsSpec.v: for each exit
   of a term, the endings that the rebuilt term may have there). The form
   [up] in SimplifyExprFormsSpec.v takes the relation between an
   accumulator and the answers under which it asks [rebuilt_under] as an
   argument [answers_of]; [uacc_relates] is one choice. A separate argument
   [answers_ok] can require [answers_fail_any], and [answers_avoid] and
   [answers_stable] of the names not in scope, which the relation does not
   give. README.md explains the terms reading, model and Rocq text of
   Simplify.

   Each theorem of the way up (the rebuilding of terms) of an [Apply_cont]
   concludes [rebuilt_under] under answers of its own, which depend on the
   entry that the upwards environment has for the continuation. The bridges
   here carry that conclusion to [after], by [rebuilt_weaker_statement]:
   - [relates_answers_statement]: answers that satisfy [uacc_answers];
   - [relates_dropping_statement]: a rewrite that drops arguments;
   - [relates_forwarded_statement]: a shortcut;
   - [relates_through_statement]: a handler inlined at its one use.
   [relates_kept_at_statement] and [relates_kept_at_dropping_statement] say
   what [after] gives at the exits by a continuation that stays: the
   answers under which [let_cont_kept_rebuilt_statement] takes the body of
   its [Let_cont]. The bridges of a shortcut or an inlined handler with a
   rewrite are in SimplifyExprUpRelationRwSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaUnusedParamsSpec FlambdaNominalSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Continuation Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec SimplifyExprContractsSpec.
From SimplifyAgainstModel Require Export SimplifyExprRewriteReadingsSpec
  SimplifyExprInlineReadingsSpec.
Import ListNotations.

(* The parts of a handler of the model. *)
Definition handler_params (h : FlambdaModel.continuation_handler)
    : list FlambdaModel.variable :=
  match h with FlambdaModel.Handler params _ _ => params end.

Definition handler_metadata_of (h : FlambdaModel.continuation_handler)
    : FlambdaModel.handler_metadata :=
  match h with FlambdaModel.Handler _ metadata _ => metadata end.

Definition handler_body (h : FlambdaModel.continuation_handler)
    : FlambdaModel.expr :=
  match h with FlambdaModel.Handler _ _ e => e end.

(* [uacc_relates] relates [uacc] to [after] at the exits by each
   continuation [k], by the entry that the upwards environment has for [k].
   [handler_of k] is the model's handler that the [Let_cont] around binds to
   [k]; for a return or exception continuation, or the toplevel, the top
   chooses it. [accepts] tests the values of an exit against the handler's
   metadata, as [handler_start] does before it binds the parameters. When
   Simplify rebuilds a single non-recursive handler, it records the rewrite
   before the continuation's entry (Simplify_let_cont_expr.v,
   [rebuild_single_non_recursive_handler]). *)
Definition uacc_relates (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaModel.continuation_handler)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : Simplify.decl.Continuation.t)
    (vars : FlambdaStateSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    (* [k] stays: where the handler accepts the values of the exit, [after]
       permits only that the rebuilt term leaves as the term does; elsewhere
       the [Let_cont] goes wrong, and [after] permits every ending. *)
    (* CR mshinwell: At an exit by [k] that the handler accepts, this case
       asks the rebuilt term to leave by [k] as the term does. Simplify may
       instead replace a Switch arm that goes to [k] by the one [Apply_cont]
       of a known handler of [k] of zero arity (Simplify_switch_expr.v). *)
    (stays X uacc k ->
     (after vars w o
      <-> (FlambdaModelExitsSpec.accepts
             (handler_metadata_of (handler_of k)) w ->
           o = FlambdaModelExitsSpec.Leaves w)))
    (* [k] is unreachable: [after] permits every ending, as in the model's rule
       for a [Let_cont] whose handler is rebuilt to [Invalid]
       ([let_cont_invalid_rebuilt_statement]). *)
    /\ (unreachable X uacc k -> after vars w o)
    (* [k] stays and its rewrite drops arguments by [mask]: as where [k] stays,
       but the rebuilt term leaves with the values that [mask] keeps. [accepts]
       tests all the values against the metadata of the handler of the term. *)
    (* CR-someday mshinwell: A rewrite with extra parameters or arguments has
       no mask under [rewrite_reads], so none of the clauses on the answers
       applies to that entry. *)
    /\ (forall mask : list bool,
          stays_dropping X W uacc k mask ->
          (after vars w o
           <-> (FlambdaModelExitsSpec.accepts
                  (handler_metadata_of (handler_of k)) w ->
                o
                = FlambdaModelExitsSpec.Leaves
                    (FlambdaModelExitsSpec.world_kept (Some mask) w))))
    (* [k] is unreachable and its rewrite has the reading [mask]: [after]
       permits every ending. *)
    /\ (forall mask : list bool,
          unreachable_dropping X W uacc k mask -> after vars w o)
    (* A shortcut is recorded for [k], with no rewrite: [after] answers as the
       closure ([answers_closed]) of [answers_forwarded] does, as in the model's
       [let_cont_forwarded_closed_statement]. *)
    /\ (forall target : FlambdaModel.apply_cont,
          rewrite_of X uacc k = None ->
          shortcut_to R X W uacc k (handler_params (handler_of k)) target ->
          (after vars w o
           <-> FlambdaModelExitsSpec.answers_closed
                 (FlambdaModelExitsSpec.answers_forwarded (cont_of X k)
                    (handler_params (handler_of k)) target after)
                 vars w o))
    (* The handler of [k] is inlinable at its one use, with no shortcut and no
       rewrite: [after] answers as [answers_through] does. *)
    /\ (forall handler' : FlambdaModel.expr,
          shortcut_of X uacc k = None ->
          rewrite_of X uacc k = None ->
          inlined_to X U I uacc k (handler_params (handler_of k))
            (FlambdaModel.hm_params_kinds
               (handler_metadata_of (handler_of k)))
            handler' ->
          (after vars w o
           <-> FlambdaModelExitsSpec.answers_through (cont_of X k)
                 (handler_params (handler_of k))
                 (handler_metadata_of (handler_of k))
                 (handler_body (handler_of k)) after vars w o))
    (* The two cases above, with a rewrite that has the reading [mask]: the
       parameters of the entry are those of the handler that [mask] keeps, and
       the answers take all the parameters of the handler. *)
    /\ (forall (mask : list bool) (target : FlambdaModel.apply_cont),
          rewrite_mask X W uacc k mask ->
          shortcut_to R X W uacc k
            (FlambdaUnusedParamsSpec.keep mask
               (handler_params (handler_of k)))
            target ->
          (after vars w o
           <-> FlambdaModelExitsSpec.answers_closed
                 (FlambdaModelExitsSpec.answers_forwarded (cont_of X k)
                    (handler_params (handler_of k)) target after)
                 vars w o))
    /\ (forall (mask : list bool) (handler' : FlambdaModel.expr),
          shortcut_of X uacc k = None ->
          rewrite_mask X W uacc k mask ->
          inlined_to X U I uacc k
            (FlambdaUnusedParamsSpec.keep mask
               (handler_params (handler_of k)))
            (FlambdaUnusedParamsSpec.keep mask
               (FlambdaModel.hm_params_kinds
                  (handler_metadata_of (handler_of k))))
            handler' ->
          (after vars w o
           <-> FlambdaModelExitsSpec.answers_through (cont_of X k)
                 (handler_params (handler_of k))
                 (handler_metadata_of (handler_of k))
                 (handler_body (handler_of k)) after vars w o))
    (* Where [k] has a rewrite with the reading [mask]: [mask_fits] holds (an
       entry for each parameter, and the dropped parameters are not free in the
       handler), and where a shortcut is recorded too, the dropped parameters
       are not free in the arguments of its target. The top statement must show
       these two clauses from [Flow.Analysis] and [UA.create], where the
       accumulator is made, and the theorem of the [Let_cont] must carry them
       down to its body. *)
    /\ (forall mask : list bool,
          rewrite_mask X W uacc k mask ->
          FlambdaModelParamsDroppedSpec.mask_fits (Some mask)
            (handler_params (handler_of k)) (handler_body (handler_of k)))
    /\ (forall (mask : list bool) (target : FlambdaModel.apply_cont),
          rewrite_mask X W uacc k mask ->
          shortcut_to R X W uacc k
            (FlambdaUnusedParamsSpec.keep mask
               (handler_params (handler_of k)))
            target ->
          forall x : FlambdaModel.variable,
            In x (FlambdaModelParamsDroppedSpec.dropped mask
                    (handler_params (handler_of k))) ->
            ~ FlambdaNominalSpec.var_free_in_simples x
                (FlambdaModel.ac_args target)).

(* [a] is weaker than [b] at every exit: [b] permits each ending that [a]
   permits, and where [b] permits an ending and not [Fails], [a] permits
   one. *)
Definition answers_weaker (a b : FlambdaModelExitsSpec.answers) : Prop :=
  forall (vars : FlambdaStateSpec.env)
    (w : FlambdaExitWorldSpec.exit_world),
    (forall o : FlambdaModelExitsSpec.ending, a vars w o -> b vars w o)
    /\ ((exists o : FlambdaModelExitsSpec.ending, b vars w o) ->
        ~ b vars w FlambdaModelExitsSpec.Fails ->
        exists o : FlambdaModelExitsSpec.ending, a vars w o).

(* A judgement [rebuilt_under] under answers weaker than [b] holds under
   [b]; it follows from the model's [rebuilt_answers_weaker_statement]. *)
Definition rebuilt_weaker_statement : Prop :=
  forall good tenv (a b : FlambdaModelExitsSpec.answers)
    (e e' : FlambdaModel.expr),
    answers_weaker a b ->
    FlambdaModelExitsSpec.rebuilt_under good tenv a e e' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv b e e'.

(* If [cmaps] holds and [uacc_relates] relates [uacc] to [after], some
   answers that satisfy [uacc_answers] for [uacc] are weaker than [after].
   The laws [cmaps] include injectivity of the continuation reading. *)
Definition relates_answers_statement : Prop :=
  forall R X U W I handler_of uacc after,
    SimplifyExprContractsSpec.cmaps X ->
    uacc_relates R X U W I handler_of uacc after ->
    exists after1 : FlambdaModelExitsSpec.answers,
      uacc_answers X uacc after1 /\ answers_weaker after1 after.

(* Where [k] stays or is unreachable and its rewrite drops arguments by
   [mask]: some answers [after0] satisfy [uacc_answers_dropping], and
   [answers_dropping] of them is weaker than [after]. *)
Definition relates_dropping_statement : Prop :=
  forall R X U W I handler_of uacc after k mask,
    uacc_relates R X U W I handler_of uacc after ->
    stays_dropping X W uacc k mask \/ unreachable_dropping X W uacc k mask ->
    exists after0 : FlambdaModelExitsSpec.answers,
      uacc_answers_dropping X W uacc k mask after0
      /\ answers_weaker
           (FlambdaModelExitsSpec.answers_dropping (cont_of X k) (Some mask)
              after0)
           after.

(* For the [Let_cont] of a continuation [k] that stays: at the exits by
   [k], [after] says what [answers_kept_at] with no mask says, whatever the
   answers [after'] that it takes for the other exits. *)
Definition relates_kept_at_statement : Prop :=
  forall R X U W I handler_of uacc after k
    (after' : FlambdaModelExitsSpec.answers),
    uacc_relates R X U W I handler_of uacc after ->
    stays X uacc k ->
    forall vars w o,
      FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
      (after vars w o
       <-> FlambdaModelExitsSpec.answers_kept_at (cont_of X k)
             (handler_metadata_of (handler_of k)) None after' vars w o).

(* The same, where [k] stays and its rewrite drops arguments by [mask]. *)
Definition relates_kept_at_dropping_statement : Prop :=
  forall R X U W I handler_of uacc after k mask
    (after' : FlambdaModelExitsSpec.answers),
    uacc_relates R X U W I handler_of uacc after ->
    stays_dropping X W uacc k mask ->
    forall vars w o,
      FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
      (after vars w o
       <-> FlambdaModelExitsSpec.answers_kept_at (cont_of X k)
             (handler_metadata_of (handler_of k)) (Some mask) after' vars w
             o).

(* Where a shortcut is recorded for [k], with no rewrite: the answers of
   [answers_forwarded] are weaker than [after]. *)
Definition relates_forwarded_statement : Prop :=
  forall R X U W I handler_of uacc after k target,
    uacc_relates R X U W I handler_of uacc after ->
    rewrite_of X uacc k = None ->
    shortcut_to R X W uacc k (handler_params (handler_of k)) target ->
    answers_weaker
      (FlambdaModelExitsSpec.answers_forwarded (cont_of X k)
         (handler_params (handler_of k)) target after)
      after.

(* Where the handler of [k] is inlined at its one use, with no shortcut and
   no rewrite: the answers of [answers_through] are weaker than [after]. *)
Definition relates_through_statement : Prop :=
  forall R X U W I handler_of uacc after k handler',
    uacc_relates R X U W I handler_of uacc after ->
    shortcut_of X uacc k = None ->
    rewrite_of X uacc k = None ->
    inlined_to X U I uacc k (handler_params (handler_of k))
      (FlambdaModel.hm_params_kinds (handler_metadata_of (handler_of k)))
      handler' ->
    answers_weaker
      (FlambdaModelExitsSpec.answers_through (cont_of X k)
         (handler_params (handler_of k))
         (handler_metadata_of (handler_of k)) (handler_body (handler_of k))
         after)
      after.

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


(* ONE RELATION BETWEEN AN UPWARDS ACCUMULATOR AND THE ANSWERS [after]
   of the way up, for the form [up] of the statements of the functions
   on expressions. Not a claim: definitions, and the statements of the
   bridges from the theorems of the way up of an [Apply_cont] to it
   (the bridges of the two cases with a rewrite are in
   SimplifyExprUpRelationRwSpec.v). It rests on the model's rules for
   exits ("every ending" at a continuation gone).

   WHY. The landed theorems of the way up conclude [rebuilt_under]
   under answers of their own: under [after] where the continuation
   stays or is unreachable ([uacc_answers]); under
   [answers_dropping k (Some mask) after] where its rewrite drops
   arguments; under [answers_forwarded k params target after] where a
   shortcut is recorded; under [answers_through k params metadata
   handler after] where its handler is inlined at its one use. The
   form [up] asks [rebuilt_under] under ONE [after], related to the
   accumulator.

   THE RELATION, [uacc_relates], has a case for each kind of entry that
   the upwards environment has for a continuation [k], at every exit
   by [k] (the exits by the other continuations are not looked at).
   [handler_of k] is the model's handler that the [Let_cont] around
   binds to [k]; its parameters are those of the last two cases, its
   metadata that of the first and the third. Where no [Let_cont]
   binds [k] (a return or exception continuation, the toplevel), the
   top chooses [handler_of k], and "accepts" is the test of the
   metadata that it chooses.
   - [k] STAYS: where the handler accepts the values of the exit (the
     model's [accepts], the test of [handler_start] before it binds),
     [after] permits only that the rebuilt term leaves as the term
     does; where it does not, EVERY ENDING (the Let_cont goes wrong
     there: the model's [answers_kept_at] with no mask);
   - [k] IS UNREACHABLE: [after] permits EVERY ENDING (the rule of a
     [Let_cont] gone, the model's [let_cont_invalid_rebuilt]);
   - ITS REWRITE DROPS ARGUMENTS by [mask]: where it stays and the
     handler accepts the values, only that the rebuilt term leaves
     with the values that [mask] keeps ("accepts" tests all the
     values against the metadata of the handler of the term:
     [answers_kept_at] with the mask); where it stays and the handler
     does not accept them, or where it is unreachable, every ending;
   - A SHORTCUT is recorded for [k] (and no rewrite): [after] answers
     as the closure of [answers_forwarded] does at [k] (the model's
     [let_cont_forwarded_closed]);
   - ITS HANDLER IS INLINABLE at its one use (no shortcut, no rewrite):
     [after] answers as [answers_through] does at [k];
   - A SHORTCUT, or AN INLINABLE HANDLER, WITH A REWRITE that reads as
     [mask]: as the two cases above, the entry's parameters reading as
     those of the handler that [mask] keeps; the answers keep all the
     handler's parameters. Where
     the handler of a non-recursive [Let_cont] is rebuilt, a rewrite is
     recorded for its continuation before its entry
     (Simplify_let_cont_expr.v, [rebuild_single_non_recursive_handler]),
     so these, and the two dropping cases, are the cases of such a
     continuation; by a reading of the text, the cases with no rewrite
     are those of a return or exception continuation of a function and
     of the toplevel;
   - WHERE [k] HAS A REWRITE THAT READS AS [mask], TWO FACTS READ FROM
     THE ACCUMULATOR: [mask_fits] (an entry for each parameter, and the
     parameters that it drops are not free in the handler), and, where
     a shortcut is recorded too, that they are not free in the
     arguments of its target. Simplify drops only the parameters that
     its data flow finds unused (the rewrite is made from the result of
     the flow analysis); NOTHING HERE PROVES IT: these two clauses are
     what the statement of the top owes of [Flow.Analysis] and
     [UA.create] where the accumulator is made, and what the unit of the
     [Let_cont] must carry down to the body. They are owed, not tested;
   - ANYTHING ELSE: nothing further is said of the answers (the two
     clauses of a rewrite above still hold wherever it reads as a
     mask). Known gaps: a Switch arm absorbed through a handler that
     is one [Apply_cont]
     ([Non_inlinable_zero_arity], Known), where the case STAYS says too
     much; a rewrite with a new wrapper (extra arguments).
   The cases are disjoint by the entry.

   WHAT [up] CARRIES BESIDE IT (the model's way up,
   FlambdaModelExitsSpec.v): [answers_fail_any after], and [answers_avoid] and
   [answers_stable] of the names not in scope. The relation does not
   give them.

   THE BRIDGES: each landed theorem of the way up gives [rebuilt_under]
   under the relation's [after], by the model's
   [rebuilt_answers_weaker] and one statement of each case: answers
   WEAKER than [after] at every exit ([answers_weaker]: each ending
   that they permit, [after] permits; and where [after] permits an
   ending and not [Fails], they permit one). The theorems of the way up
   are not stated again: they read an unreachable continuation with
   "only [Fails]", and one that stays with "only as the term does",
   which are weaker than "every ending" and than the relation's form.
   The bridge of unit 1 and of the trap unit takes the landed laws of
   the maps of continuations ([cmaps]: no two continuations read as
   one): where two continuations read as one, one staying and one
   unreachable, no answers read as the landed [uacc_answers] says.
   Two more bridges are for the unit of the [Let_cont]: where [k]
   stays, with no mask or dropping by [mask], [after] says at the
   exits by [k] what the model's [answers_kept_at] says, so that the
   body may be given to the model's [let_cont_kept_rebuilt].

   No REACH line: definitions and statements about the readings and the
   model's answers; no statement here is about a run of Simplify. This
   file follows no file of the compiler; it names functions of
   Simplify's Rocq text and writes out none. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaUnusedParamsSpec FlambdaNominalSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Continuation Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec SimplifyExprContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprRewriteReadingsSpec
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

(* THE RELATION. *)
Definition uacc_relates (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (handler_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.continuation_handler)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : SimplifyPort.decl.Continuation.t)
    (vars : FlambdaSemanticsSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    (stays X uacc k ->
     (after vars w o
      <-> (FlambdaModelExitsSpec.accepts
             (handler_metadata_of (handler_of k)) w ->
           o = FlambdaModelExitsSpec.Leaves w)))
    /\ (unreachable X uacc k -> after vars w o)
    /\ (forall mask : list bool,
          stays_dropping X W uacc k mask ->
          (after vars w o
           <-> (FlambdaModelExitsSpec.accepts
                  (handler_metadata_of (handler_of k)) w ->
                o
                = FlambdaModelExitsSpec.Leaves
                    (FlambdaModelExitsSpec.world_kept (Some mask) w))))
    /\ (forall mask : list bool,
          unreachable_dropping X W uacc k mask -> after vars w o)
    /\ (forall target : FlambdaModel.apply_cont,
          rewrite_of X uacc k = None ->
          shortcut_to R X W uacc k (handler_params (handler_of k)) target ->
          (after vars w o
           <-> FlambdaModelExitsSpec.answers_closed
                 (FlambdaModelExitsSpec.answers_forwarded (cont_of X k)
                    (handler_params (handler_of k)) target after)
                 vars w o))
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

(* [a] is weaker than [b] at every exit: each ending that [a] permits,
   [b] permits; where [b] permits an ending and not [Fails], [a]
   permits one. *)
Definition answers_weaker (a b : FlambdaModelExitsSpec.answers) : Prop :=
  forall (vars : FlambdaSemanticsSpec.env)
    (w : FlambdaExitWorldSpec.exit_world),
    (forall o : FlambdaModelExitsSpec.ending, a vars w o -> b vars w o)
    /\ ((exists o : FlambdaModelExitsSpec.ending, b vars w o) ->
        ~ b vars w FlambdaModelExitsSpec.Fails ->
        exists o : FlambdaModelExitsSpec.ending, a vars w o).

(* Of the model, through [rebuilt_answers_weaker]: a judgement under
   weaker answers gives the judgement under [after]. *)
Definition rebuilt_weaker_statement : Prop :=
  forall good tenv (a b : FlambdaModelExitsSpec.answers)
    (e e' : FlambdaModel.expr),
    answers_weaker a b ->
    FlambdaModelExitsSpec.rebuilt_under good tenv a e e' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv b e e'.

(* Unit 1 and the trap unit: some answers that the accumulator reads
   with the landed [uacc_answers] are weaker than [after]. *)
Definition relates_answers_statement : Prop :=
  forall R X U W I handler_of uacc after,
    SimplifyExprContractsSpec.cmaps X ->
    uacc_relates R X U W I handler_of uacc after ->
    exists after1 : FlambdaModelExitsSpec.answers,
      uacc_answers X uacc after1 /\ answers_weaker after1 after.

(* The unit of dropped arguments. *)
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

(* The unit of the [Let_cont], where [k] stays: at the exits by [k],
   [after] says what [answers_kept_at] with no mask says, whatever
   the answers [after'] that it takes for the other exits. *)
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

(* The same, where [k] stays and its rewrite drops arguments. *)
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

(* The unit of a shortcut. *)
Definition relates_forwarded_statement : Prop :=
  forall R X U W I handler_of uacc after k target,
    uacc_relates R X U W I handler_of uacc after ->
    rewrite_of X uacc k = None ->
    shortcut_to R X W uacc k (handler_params (handler_of k)) target ->
    answers_weaker
      (FlambdaModelExitsSpec.answers_forwarded (cont_of X k)
         (handler_params (handler_of k)) target after)
      after.

(* The unit of a handler inlined at its one use. *)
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

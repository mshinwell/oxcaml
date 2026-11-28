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

(* (U) THE WAY UP OF AN [Apply_cont], SECOND UNIT: ARGUMENTS DROPPED.
   The statement of [rebuild_apply_cont] of Simplify
   (Simplify_apply_cont_expr.v) where the continuation has a rewrite
   that drops some of its arguments and adds none
   (SimplifyExprRewriteReadingsSpec.v, [rewrite_reads]: a mask).

   Under the readings, the groups of contracts and ALL the premises
   that it shows (no trap action, no specialised use, no shortcut, no
   handler inlined in place, a rewrite that reads as a mask): let
   Simplify's data describe the model's [ac_m] under [tenv]
   (SimplifyExprReadingsSpec.v, [apply_cont_described]), the rewrite of
   its continuation read as [mask], the accumulator read, at the exits
   by that continuation with the values kept, as [after]
   ([uacc_answers_dropping]), and its free names as [names]. Let
   [after_rebuild] give [Q] on return for every rebuilt term that reads
   as a term [e'] that is a rebuilding of [ac_m] under [tenv] and
   [answers_dropping k (Some mask) after]
   (FlambdaModelExitsSpec.rebuilt_under, answers_dropping), and every
   accumulator whose upwards environment and creation accumulator are
   those of [uacc] and whose free names are [names] and those of [e'].
   Then [rebuild_apply_cont] gives [Q] on return. Nothing says that
   [after_rebuild] is called, nor anything of a run that fails.
   [rebuilt_under] IS RELATIVE TO THE ANSWERS and to starts with
   [good], with closed static code and in range: [e'] ends as they say
   of the exits of [ac_m]; it is not by itself that [e'] refines
   [ac_m] (SimplifyApplyContUpSpec.v says what more a refinement asks).
   WHERE THE CONTINUATION IS UNREACHABLE, the branch of Simplify's text
   builds [Invalid], and [after] permits only [Fails]; that does not
   prove that it is unreachable.

   NOT COVERED, each by a premise of the statement: an [Apply_cont] with
   a trap action; a use that the specialisation map sends to another
   continuation; a continuation with a shortcut, or whose handler is
   inlined in place; a rewrite that adds parameters or uses one as an
   invariant, or that records for a use a non-empty or invalid entry
   of extra arguments ([rewrite_reads] asks of every use none, or the
   empty list).

   WHERE [rebuild_apply_cont] STOPS, nothing is said ("if it returns"):
   at a fatal error (a mask of another length than the arguments, a
   continuation that the environment does not know); at an exception of
   a declared function that it calls. NOT SAID: that it returns. The
   limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: reach not shown (it is of the shape that a continuation bound
   by a [Let_cont] takes, a rewrite read as a mask; the test
   t51_witness_up, outside this tree, checks on states built by hand
   some clauses of the premises that a run decides, [uacc_names] in
   part only; it is not an instance of a whole run in which every
   premise holds). On runs of Simplify on the tree's test units, the
   premises that a run decides hold together on 166 of 5433 checked
   calls (a count outside this tree: version 10 of the table of reach,
   row "rebuild_apply_cont_dropping"), that the rewrite reads as a mask
   decided for every use that the rewrite records; [uacc_names] is
   decided in part only, and [uacc_answers_dropping], what is asked of
   [after_rebuild] and of [Q] for every state, and the claims of the
   groups of contracts are decided by no run.

   COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A
   claim that it assumes has a witness in which the compiler returns, at
   a store that is well typed and whose table entry for a handle of an
   auxiliary simple holds a bare constant. The fixed reading reads that
   handle as a variable, and gives the readings of structure, of names
   and of substitution that the witness needs. No history of the
   compiler's public calls is shown to make that particular store; a
   reading that refuses flagged simples excludes it. This does not say
   that no history of public calls can give a witness against the claim.
   The formal statement has no explicit guard requiring an admitted
   public-call history.

   The proofs are in SimplifyApplyContDropProofs.v. This file follows no
   file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Rebuilt_expr Simple Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

Definition rebuild_apply_cont_dropping_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      stays_dropping X W uacc (fst (fst (ac_parts X ac))) mask
      \/ unreachable_dropping X W uacc (fst (fst (ac_parts X ac))) mask ->
      uacc_answers_dropping X W uacc (fst (fst (ac_parts X ac))) mask after ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaModel.ac_continuation ac_m) (Some mask) after)
           (FlambdaModel.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.

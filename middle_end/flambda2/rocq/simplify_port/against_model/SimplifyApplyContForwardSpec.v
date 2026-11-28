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

(* (U) THE WAY UP OF AN [Apply_cont], THIRD UNIT: A SHORTCUT FOLLOWED.
   The statement of [rebuild_apply_cont] of Simplify
   (Simplify_apply_cont_expr.v) where the upwards environment records
   for the continuation a shortcut that reads as the parameters
   [params] and one application [target]
   (SimplifyExprRewriteReadingsSpec.v, [shortcut_to]). That is a
   READING OF THE RECORDED DATA, not a proof that the handler was
   rebuilt to [target]. Simplify puts [target] in place, with the
   arguments for the parameters.

   Under the readings, the groups of contracts and ALL the premises that
   it shows (no trap action, no specialised use, no rewrite of the
   arguments, distinct parameters, and the continuation of [target]
   stays): let Simplify's data describe the model's [ac_m] under [tenv]
   (SimplifyExprReadingsSpec.v, [apply_cont_described]) and the free
   names of the accumulator read as [names]. Let [after_rebuild] give
   [Q] on return for every rebuilt term that reads as a term [e'] that
   is a rebuilding of [ac_m] under [tenv] and
   [answers_forwarded k params target after], for any [after]
   (FlambdaModelExitsSpec.rebuilt_under, answers_forwarded: an exit by
   [k] is answered by the exit of [target] with the parameters bound to
   the values of the exit, and by [Fails] where an argument of [target]
   has no value), and every accumulator whose upwards environment and
   creation accumulator are those of [uacc] and whose free names are
   [names] and those of [e']. Then [rebuild_apply_cont] gives [Q] on
   return. Nothing says that [after_rebuild] is called, nor anything of
   a run that fails. NOR WHAT [e'] IS: that it is the application
   [target] with the arguments put for the parameters is what
   Simplify's text builds, not a consequence of [rebuilt_under] alone.
   [rebuilt_under] IS RELATIVE TO THE ANSWERS and to starts with
   [good], with closed static code and in range; it is not by itself
   that [e'] refines [ac_m]
   (SimplifyApplyContUpSpec.v says what more a refinement asks).

   NOT COVERED, each by a premise of the statement: an [Apply_cont] with
   a trap action; a use that the specialisation map sends to another
   continuation; a continuation with a shortcut and a rewrite of its
   arguments both; a target whose continuation is inlined in place or
   unreachable; parameters that are not distinct.

   WHERE [rebuild_apply_cont] STOPS, nothing is said ("if it returns"):
   at a fatal error (a continuation that the environment does not
   know, a shortcut map that is not closed under shortcuts); at an
   exception of a declared function that it calls (as many arguments
   as parameters are needed). NOT SAID: that it returns. The limits of
   every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: reaches no term that Simplify makes: it asks no rewrite, and
   only a continuation bound by a [Let_cont] has a shortcut, and
   Simplify records a rewrite for every such continuation. On runs of
   Simplify on the tree's test units, the premises that a run decides
   hold together on 0 of 5433 checked calls (a count outside this
   tree: the tester's table of reach, version 7); [uacc_names] is
   decided in part only, and what is asked of [after_rebuild] and of
   [Q] for every state and the claims of the groups of contracts are
   decided by no run.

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

   The proofs are in SimplifyApplyContForwardProofs.v. This file follows
   no file of the compiler. *)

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

Definition rebuild_apply_cont_forwarded_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (params : list FlambdaModel.variable)
      (target : FlambdaModel.apply_cont)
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
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = None ->
      shortcut_to R X W uacc (fst (fst (ac_parts X ac))) params target ->
      NoDup params ->
      target_stays X uacc target ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_forwarded
              (FlambdaModel.ac_continuation ac_m) params target after)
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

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


(* (U) THE WAY UP OF AN [Apply_cont]: ARGUMENTS DROPPED, THEN A SHORTCUT
   FOLLOWED. The statement of [rebuild_apply_cont] of Simplify
   (Simplify_apply_cont_expr.v) where the continuation has a rewrite
   that reads as a mask (SimplifyExprRewriteReadingsSpec.v,
   [rewrite_reads]) AND the upwards environment records for it a
   shortcut that reads as the parameters [params] and one application
   [target] ([shortcut_to]). This is the case of a continuation that a
   non-recursive [Let_cont] binds and whose handler was rebuilt to one
   [Apply_cont]: where the handler of such a [Let_cont] is rebuilt, a
   rewrite is recorded for its continuation before the shortcut
   (Simplify_let_cont_expr.v, [rebuild_single_non_recursive_handler]),
   and the shortcut has the parameters that the rewrite keeps.
   Simplify keeps the arguments that the mask keeps
   (EB.rewrite_apply_cont), then puts [target] in place with those
   arguments for the parameters
   (EB.apply_continuation_shortcuts).

   Under the readings, the groups of contracts and ALL the premises that
   it shows (no trap action, no specialised use, a rewrite that reads as
   a mask, a shortcut, distinct parameters, and the continuation of
   [target] stays): let Simplify's data describe the model's [ac_m]
   under [tenv] (SimplifyExprReadingsSpec.v, [apply_cont_described])
   and the free names of the accumulator read as [names]. Let
   [after_rebuild] give [Q] on return for every rebuilt term that reads
   as a term [e'] that is a rebuilding of [ac_m] under [tenv] and
   [answers_dropping k (Some mask) (answers_forwarded k params target
   after)], for any [after] (FlambdaModelExitsSpec.rebuilt_under: an
   exit by [k] is answered, with the values that the mask keeps, by the
   exit of [target] with the parameters bound to them, and by [Fails]
   where an argument of [target] has no value), and every accumulator
   whose upwards environment and creation accumulator are those of
   [uacc] and whose free names are [names] and those of [e']. Then
   [rebuild_apply_cont] gives [Q] on return. Nothing says that
   [after_rebuild] is called, nor anything of a run that fails. NOR
   WHAT [e'] IS: that it is the application [target] with the kept
   arguments put for the parameters is what Simplify's text builds, not
   a consequence of [rebuilt_under] alone. [rebuilt_under] IS RELATIVE
   TO THE ANSWERS and to starts with [good], with closed static code
   and in range; it is not by itself that [e'] refines [ac_m]
   (SimplifyApplyContUpSpec.v says what more a refinement asks).

   NOT COVERED, each by a premise of the statement: an [Apply_cont] with
   a trap action; a use that the specialisation map sends to another
   continuation; a rewrite that adds parameters or uses one as an
   invariant, or that records for a use a non-empty or invalid entry
   of extra arguments; a target whose continuation is inlined in place
   or unreachable; parameters that are not distinct.

   WHERE [rebuild_apply_cont] STOPS, nothing is said ("if it returns"):
   at a fatal error (a mask of another length than the arguments, a
   continuation that the environment does not know, a shortcut map
   that is not closed under shortcuts); at an exception of a declared
   function that it calls (as many kept arguments as parameters are
   needed). NOT SAID: that it returns. The limits of every theorem over
   the contracts are in the head of SimplifyContractsSpec.v.

   REACH: reach not shown (no run of Simplify on a term in which all
   its premises hold together is recorded). On runs of Simplify on the
   tree's test units, the premises that a run decides hold together on
   44 of 5433 checked calls (a count outside this tree: version 10 of
   the table of reach, row "rebuild_ac_dropped_forwarded"), that the
   rewrite reads as a mask decided for every use that the rewrite
   records; [uacc_names] is decided in part only, and what is asked of
   [after_rebuild] and of [Q] for every state and the claims of the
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

   The proofs are in SimplifyApplyContDropForwardProofs.v. The
   statement takes the form of those of SimplifyApplyContDropSpec.v
   and SimplifyApplyContForwardSpec.v, with the premise of no shortcut
   of the first and that of no rewrite of the second left out. It was
   written from Simplify's Rocq text, which it names; no
   implementation of the compiler is written out in it. *)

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

Definition rebuild_ac_dropped_forwarded_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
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
      rewrite_mask X W uacc (fst (fst (ac_parts X ac))) mask ->
      shortcut_to R X W uacc (fst (fst (ac_parts X ac))) params target ->
      NoDup params ->
      target_stays X uacc target ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaModel.ac_continuation ac_m) (Some mask)
              (FlambdaModelExitsSpec.answers_forwarded
                 (FlambdaModel.ac_continuation ac_m) params target after))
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

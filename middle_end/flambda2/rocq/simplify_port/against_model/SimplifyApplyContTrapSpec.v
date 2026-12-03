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


(* (U) THE WAY UP OF AN [Apply_cont] WITH A TRAP ACTION. THIS THEOREM
   USES THE MACHINE OF semantics/FlambdaSemanticsSpec.v, WHICH GOES BY
   CONTINUATION NAMES, DOES NOT EXECUTE TRAP ACTIONS AND HAS NO STACK OF
   EXCEPTION HANDLERS. THE MODEL ALSO HAS A MACHINE WITH A STACK OF
   EXCEPTION HANDLERS AND CALLS (wellformed/FlambdaTrapSpec.v). The
   theorem [stack_agrees] (wellformed/FlambdaTrapProofs.v,
   [stack_agrees_statement]) equates the behaviours of the two machines
   for an expression whose binders are distinct ([binders_distinct]) and
   that passes [traps_well_formed]: it starts with empty variable,
   continuation and static environments, an empty heap and [no_reads],
   and the stack machine initially has the unit's exception handler
   installed. This relates the two model machines, not the backend's
   generated code. THIS THEOREM ABOUT SIMPLIFY DOES NOT ESTABLISH THOSE
   TWO CHECKS FOR THE REBUILT UNIT; ITS NAME-BASED GUARANTEE ALONE DOES
   NOT SHOW THAT THE TRAP ACTION KEPT OR CLEARED IS CORRECT FOR THE
   STACK MACHINE. The unreachable branch reads an unreachable
   continuation as the first unit of the way up does, and changes with
   it when the model's reading changes.

   It is the statement of [rebuild_apply_cont] of Simplify
   (Simplify_apply_cont_expr.v) where the application may have a trap
   action, which Simplify keeps, or clears where its handler is not in
   the upwards environment or was demoted
   ([clear_demoted_trap_action]); the application is not a raise in
   the compiler's sense ([Apply_cont.is_raise]: a [Pop] of the handler
   that it applies, with a raise kind or not), so that
   [patch_unused_exn_bucket] does nothing.

   Under the readings, the groups of contracts and ALL the premises that
   it shows (not a raise, no specialised use, no shortcut, no rewrite,
   no handler inlined in place): let Simplify's data describe the
   model's [ac_m] under [tenv] (SimplifyExprReadingsSpec.v,
   [apply_cont_described]), the accumulator read as [after] and its
   free names as [names]. Let [after_rebuild] give [Q] on return for
   every rebuilt term that reads as a term [e'] that is a rebuilding of
   [ac_m] under [tenv] and [after] (FlambdaModelExitsSpec.rebuilt_under),
   and every accumulator whose upwards environment and creation
   accumulator are those of [uacc] and whose free names are [names] and
   those of [e']. Then [rebuild_apply_cont] gives [Q] on return.
   Nothing says that [after_rebuild] is called, nor anything of a run
   that fails. [rebuilt_under] IS RELATIVE TO [after] and to starts with
   [good], with closed static code and in range; it is not by itself
   that [e'] refines [ac_m] (SimplifyApplyContUpSpec.v says what more a
   refinement asks). WHERE THE CONTINUATION IS UNREACHABLE, the branch
   of Simplify's text builds [Invalid], and [uacc_answers] says that
   [after] permits only [Fails] at its exits; that does not prove that
   the continuation is unreachable.

   It covers an application without a trap action too; the first unit
   of the way up (SimplifyApplyContUpSpec.v) states that case with fewer
   contracts.

   NOT COVERED, each by a premise of the statement: a raise (a [Pop] of
   the handler that the application applies); a use that the
   specialisation map sends to another continuation; a continuation
   with a shortcut, with a rewrite of its arguments, or whose handler
   is inlined in place.

   WHERE [rebuild_apply_cont] STOPS, nothing is said ("if it returns"):
   at the fatal error of [UE.find_continuation] for a continuation that
   the environment does not know; at an exception of a declared
   function that it calls. NOT SAID: that it returns. The limits of
   every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: reach not shown; it can reach only the return or exception
   continuation of a function or of the unit (it asks no rewrite, and
   Simplify records a rewrite for every continuation whose [Let_cont]
   handler it rebuilds). The table of reach outside this tree has no row
   for it.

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

   The proofs are in SimplifyApplyContTrapProofs.v. The statement takes
   the form of that of SimplifyApplyContUpSpec.v, with the group
   [traps] added and the premise of no trap action replaced by that of
   no raise. It was written from Simplify's Rocq text, which it names;
   no implementation of the compiler is written out in it. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Rebuilt_expr Simple Simplify_common Trap_action Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprTrapContractsSpec.
Import ListNotations.

Definition rebuild_apply_cont_trap_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U -> traps X ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (forall (h : SimplifyPort.decl.Continuation.t)
         (rk : option SimplifyPort.decl.Trap_action.Raise_kind.t),
         snd (ac_parts X ac) = Some (SimplifyPort.decl.Trap_action.Pop h rk)
         -> h <> fst (fst (ac_parts X ac))) ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      stays X uacc (fst (fst (ac_parts X ac)))
      \/ unreachable X uacc (fst (fst (ac_parts X ac))) ->
      uacc_answers X uacc after ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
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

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


(* The theorem here, proved in SimplifyApplyContTrapDemandsProofs.v, is
   [rebuild_apply_cont_trap_statement] (SimplifyApplyContTrapSpec.v), about
   [rebuild_apply_cont] on an [Apply_cont] that may have a trap action,
   with one more fact given to [after_rebuild] about the rebuilt term [e']:
   [trap_demands_kept ac_m e']. Under a stack of handlers, the model's
   check of trap actions ([trap_demands], wellformed/FlambdaWellFormedSpec.v)
   gives the demands of a term: the continuations that it may go to, each
   with the stack at entry. Where Simplify keeps the trap action or builds
   [Invalid], the first case of [trap_demands_kept] holds; where it clears
   the action, the second holds. README.md explains the term model. This
   file follows no file of the compiler.

   In middle_end/flambda2/simplify/, [clear_demoted_trap_action]
   (simplify_common.ml 376 to 384, called from simplify_apply_cont_expr.ml
   97 to 99 and simplify_switch_expr.ml 84 to 86) clears a trap action
   naming [h] unless [h] is in the upwards environment and is not a demoted
   exception handler (upwards_acc.ml 164 to 165). The claim
   cleared_trap_handler_gone, stated in words only and not a premise, is
   that the output then binds no exception handler [h] and keeps no trap
   action naming [h], and that every kept trap action names an exception
   handler of the output. A handler stops being one when it is demoted
   (simplify_let_cont_expr.ml 1394 to 1401, join_points.ml 430 to 436,
   downwards_acc.ml 261 to 264), when its [Let_cont] is removed
   (simplify_let_cont_expr.ml 414 to 444) or when it has no use (1613 to
   1635). *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaWellFormedSpec.
From OxCamlFlambda2 Require FlambdaDemoteDemandsSpec.
From SimplifyAgainstModel Require Export SimplifyApplyContTrapSpec.

(* Where the check gives [ac_m] the demands [ds] under [ts], it gives [e']
   under [ts] demands among [ds], or the same holds with the handler that the
   trap action of [ac_m] names taken out of [ts] and of the stacks of [ds]. *)
(* CR-someday mshinwell: [trap_demands_kept] has no reading of the whole output
   unit that identifies the [Let_cont] of the cleared handler. *)
Definition trap_demands_kept (ac_m : FlambdaApplyContExpr.apply_cont)
    (e' : FlambdaTermLanguage.expr) : Prop :=
  forall (ts : FlambdaWellFormedSpec.trap_stack)
    (ds : FlambdaWellFormedSpec.demands),
    FlambdaWellFormedSpec.apply_cont_demands ts ac_m = Some ds ->
    (exists ds' : FlambdaWellFormedSpec.demands,
       FlambdaWellFormedSpec.trap_demands ts e' = Some ds' /\ incl ds' ds)
    (* CR-someday mshinwell: Link removal of [h] from the stack to the
       absence of an exception handler [h] in the output, and establish the
       premises of [trap_demands_demoted] (FlambdaDemoteProofs.v): no call
       in the body uses [h] as its exception continuation, the body does not
       bind [h] again, and its binders are distinct. If the binding is
       removed, show that an unused [h] is not free after its trap actions
       are stripped and that the stripped body alone passes under the
       original stack with demands among those of the original [Let_cont]. *)
    \/ (exists h : FlambdaIdentifiers.continuation,
          option_map FlambdaApplyContExpr.trap_action_handler
            (FlambdaApplyContExpr.ac_trap_action ac_m)
          = Some h
          /\ exists ds' : FlambdaWellFormedSpec.demands,
               FlambdaWellFormedSpec.trap_demands
                 (FlambdaDemoteDemandsSpec.trap_stack_without h ts) e'
               = Some ds'
               /\ FlambdaDemoteDemandsSpec.demands_below
                    (FlambdaDemoteDemandsSpec.trap_stack_without h) ds ds').

Definition rebuild_apply_cont_trap_demands_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U -> traps X ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: This premise leaves out a raise: a [Pop] of the
         continuation that the [Apply_cont] applies. *)
      (forall (h : Simplify.decl.Continuation.t)
         (rk : option Simplify.decl.Trap_action.Raise_kind.t),
         snd (ac_parts X ac) = Some (Simplify.decl.Trap_action.Pop h rk)
         -> h <> fst (fst (ac_parts X ac))) ->
      (* CR-someday mshinwell: The next two premises leave out a use that the
         specialisation map sends to another continuation, and a continuation
         with a shortcut, with a rewrite of its arguments, or whose handler is
         inlined in place. *)
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      stays X uacc (fst (fst (ac_parts X ac)))
      \/ unreachable X uacc (fst (fst (ac_parts X ac))) ->
      uacc_answers X uacc after ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         trap_demands_kept ac_m e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.

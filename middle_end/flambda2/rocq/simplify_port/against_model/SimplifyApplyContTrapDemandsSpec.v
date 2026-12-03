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


(* THE WAY UP OF AN [Apply_cont] WITH A TRAP ACTION, WITH WHAT IT DEMANDS
   OF THE TRAPS. The statement; the proof is in
   SimplifyApplyContTrapDemandsProofs.v.

   WHAT IS NOT SHOWN, FIRST.
   (a) WHERE SIMPLIFY CLEARS A TRAP ACTION, the rebuilt term passes the
   model's check of trap actions only under the stack without the handler
   [h] that the action names; that is right only if [h] is no exception
   handler of the same output. NOTHING PROVED LINKS THE TWO. The places,
   in middle_end/flambda2/simplify/: the trap action [Push h] or [Pop h]
   is cleared by [clear_demoted_trap_action] (simplify_common.ml 376 to
   384; called from simplify_apply_cont_expr.ml 97 to 99 and
   simplify_switch_expr.ml 84 to 86) unless
   [UE.mem_continuation (UA.uenv uacc) h] holds and
   [UA.is_demoted_exn_handler uacc h] does not (upwards_acc.ml 164 to
   165). A handler stops being an exception handler of the output in
   three ways: it is DEMOTED where no use of it escapes
   (simplify_let_cont_expr.ml 1394 to 1401, [join_result.escapes] of
   join_points.ml 430 to 436, [DA.demote_exn_handler] of
   downwards_acc.ml 261 to 264), and is then rebuilt as a normal
   handler; its [Let_cont] is REMOVED leaving the body where the
   continuation has no occurrence outside trap actions
   (simplify_let_cont_expr.ml 414 to 444); or its continuation HAS NO
   USE AT ALL (simplify_let_cont_expr.ml 1613 to 1635, "Continuation
   unused, no need to traverse its handler"): the handler is not
   simplified, the continuation is never put in the upwards
   environment, and no [Let_cont] is rebuilt for it (a push or a pop is
   not a use). THE LINK IS THE CLAIM [cleared_trap_handler_gone], IN
   WORDS JUST BELOW; IT IS NOT A PREMISE OF THE STATEMENT OF THIS FILE
   AND IT IS NOT PROVED.
   It is not stated in Rocq: no landed definition reads a whole output,
   nor the [Let_cont] of [h] in it.
     1. Where [clear_demoted_trap_action] clears a trap action naming
        [h], the output has no exception handler [h]: [h] was demoted
        (its [Let_cont] is rebuilt with a normal handler), its
        [Let_cont] was removed leaving the body, or [h] had no use and
        the output binds it nowhere.
     2. Then every trap action naming [h] in the output is cleared; none
        is kept.
     3. Conversely, a trap action naming [h] is kept only where the
        [Let_cont] of [h] keeps an exception handler.
   WHAT THE COUNT SHOWS (on the 79 implementations of the standard
   library, at default flags and at -O3, each also with the n-way join,
   which gives the same counts here): Simplify clears no trap action at
   default flags and 24
   at -O3, all 24 by the third way (the continuation has no use; 20 of
   them where Simplify is not rebuilding terms); no cleared trap action
   names a continuation that the returned term binds as an exception
   handler; of the trap actions of the returned terms (2968 at default
   flags, 3149 at -O3) none names a continuation bound as anything but
   an exception handler. WHAT IT DOES NOT SHOW: it is one library; the
   standard library never demotes a handler (of 283 and 362 exception
   handlers met, none), so clearing because of demotion is exercised by
   a made source of three lines only (a raise caught in the same
   function: three trap actions cleared, the handler bound in the
   output as a normal handler); a made source of five lines shows the
   third way at default flags ([let f x = try (try ext x with _ -> 0)
   with Not_found -> 1], [ext] external: the push and the pop of the
   outer handler are cleared). That clearing is RIGHT (that no
   exception can reach the handler) is not tested: only that the
   decision to clear and the fate of the handler agree in the output.
   With the claim, what the model gives (rewrites/continuations/
   FlambdaDemoteProofs.v). In each of the three ways the model's step is
   [trap_demands_demoted]: under its three premises ([called_with_exn h
   body = false]: no call of the body has [h] as its exception
   continuation; [binds_continuation h body = false]: [h] is not bound
   again in the body; [binders_distinct body = true]), a passing check
   of the [Let_cont] of [h] gives the passing check of the [Let_cont] of
   [h] with its handler cleared ([clear_exn_handler]) around the body
   with the trap actions of [h] taken out ([strip_traps]), with demands
   among those of the first; and since the first check passes, [h] is
   not on the stack, so the stack without [h] is the stack. Where [h]
   is demoted, that is the output. Where [h] had no use, or its
   [Let_cont] was removed, the output has no [Let_cont] of [h]: there
   the step is a lemma of the model that is NOT IN THIS TREE,
   [trap_demands_stripped_unused] (of a file
   FlambdaTrapUnusedLetContProofs.v for rewrites/continuations/): under
   the same three premises and if [h] is not free in the stripped body,
   the stripped body alone passes under [ts] with demands among those
   of the [Let_cont]. A PUSH OR A POP NAMING [h] IS A FREE OCCURRENCE OF
   [h] in the model ([apply_cont_continuations] has the handler of a
   trap action), so that lemma is of the body AFTER the trap actions of
   [h] are taken out, not of the body the compiler was given; and its
   use for Simplify needs a bridge from the compiler's "no use of [h]"
   to "[h] is not free in the stripped body", WHICH IS NOT PROVED.
   NOTHING SHOWS OF SIMPLIFY'S OUTPUT the three premises of
   [trap_demands_demoted]: that no call has [h] as its exception
   continuation, that [h] is not bound again, and that the binders are
   distinct ((c) below).
   (b) The model's [stack_agrees] (wellformed/FlambdaTrapProofs.v), that
   the machine with a stack of handlers agrees with the machine that goes
   by continuation names, is of a WHOLE UNIT, from the empty
   environments, whose binders are distinct and which passes
   [traps_well_formed]. This statement is of ONE [Apply_cont]: one step
   toward "Simplify's output follows the discipline of trap actions", and
   not that. The other ways up that make or keep a trap action (the arms
   of a [Switch], the exception continuation of an [Apply], the way up of
   a [Let_cont]) and their composition into the check of a whole unit are
   not here.
   (c) Nothing shows that the binders of Simplify's output are distinct
   ([binders_distinct]), which [stack_agrees] asks.
   A [Pop] of the continuation that it applies (a raise) is still shut
   out, by the premise of the landed statement.

   WHAT THE STATEMENT IS. [rebuild_apply_cont_trap_statement]
   (SimplifyApplyContTrapSpec.v) is of the machine of
   semantics/FlambdaSemanticsSpec.v, which goes by continuation names and
   has no stack of exception handlers. This statement is that one, WORD
   FOR WORD, WITH ONE MORE FACT given to [after_rebuild] of the term [e']
   that it is given: [trap_demands_kept ac_m e'], a fact of the model's
   check of trap actions (wellformed/FlambdaWellFormedSpec.v:
   [apply_cont_demands] of an [Apply_cont], [trap_demands] of an
   expression, each under a stack of handlers). No premise more.

   [trap_demands_kept ac_m e']: under every stack [ts] at which
   [apply_cont_demands ts ac_m] is [Some ds], EITHER [e'] demands, under
   [ts], demands among [ds]; OR the trap action of [ac_m] names a
   handler [h], and [e'] demands, under the stack without [h]
   ([trap_stack_without h ts]), demands that are those of [ds] with [h]
   taken out of their stacks ([demands_below (trap_stack_without h)]).
   The second is the form of the model's lemma [apply_cont_demands_strip]
   (rewrites/continuations/FlambdaDemoteProofs.v), of [strip_trap].

   BY THE BRANCHES OF THE TEXT: where the trap action is kept, [e'] has
   it, and its demands are those of [ac_m] (the first); where the
   continuation is unreachable, [e'] is [Invalid], which demands nothing
   (the first); WHERE IT IS CLEARED, [e'] has no trap action: of a
   [Push h] it demands under [ts] what is not among the demands of
   [ac_m], and of a [Pop h] likewise; under the stack without [h] it
   demands those of [ac_m] with [h] taken out (the second). That is (a).

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel FlambdaWellFormedSpec.
From OxCamlFlambda2 Require FlambdaDemoteDemandsSpec.
From SimplifyPortAgainstModel Require Export SimplifyApplyContTrapSpec.

(* THE REBUILT TERM DEMANDS NO MORE OF THE TRAPS THAN THE ONE GIVEN: the
   whole of it is the head's [trap_demands_kept]. *)
Definition trap_demands_kept (ac_m : FlambdaModel.apply_cont)
    (e' : FlambdaModel.expr) : Prop :=
  forall (ts : FlambdaWellFormedSpec.trap_stack)
    (ds : FlambdaWellFormedSpec.demands),
    FlambdaWellFormedSpec.apply_cont_demands ts ac_m = Some ds ->
    (exists ds' : FlambdaWellFormedSpec.demands,
       FlambdaWellFormedSpec.trap_demands ts e' = Some ds' /\ incl ds' ds)
    \/ (exists h : FlambdaModel.continuation,
          option_map FlambdaModel.trap_action_handler
            (FlambdaModel.ac_trap_action ac_m)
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
         trap_demands_kept ac_m e' ->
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

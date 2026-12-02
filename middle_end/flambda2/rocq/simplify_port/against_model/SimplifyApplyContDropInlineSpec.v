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


(* (U) THE WAY UP OF AN [Apply_cont]: ARGUMENTS DROPPED, THEN THE
   HANDLER INLINED AT ITS ONE USE. The statement of [rebuild_apply_cont]
   of Simplify (Simplify_apply_cont_expr.v) where the continuation has
   a rewrite that reads as a mask (SimplifyExprRewriteReadingsSpec.v,
   [rewrite_reads]) AND the upwards environment holds it as
   [Linearly_used_and_inlinable], with the parameters that the rewrite
   keeps. This is the case of a continuation that a non-recursive
   [Let_cont] binds and whose handler is inlined at its one use: where
   the handler of such a [Let_cont] is rebuilt, a rewrite is recorded
   for its continuation before the entry (Simplify_let_cont_expr.v,
   [rebuild_single_non_recursive_handler]).
   Simplify keeps the arguments that the mask keeps
   (EB.rewrite_apply_cont), then puts the rebuilt handler in the place
   of the application under a [Let] of each parameter to its kept
   argument, and none where the argument is the variable of that same
   parameter (inline_linearly_used_continuation).

   The statement is that of SimplifyApplyContInlineSpec.v with the
   premise of no rewrite replaced by that of a rewrite that reads as
   [mask], and the arguments of the application read through the mask:
   the start of the handler, the premise of capture and the term
   [e'] are of the arguments that [mask] keeps; [params] and [metadata]
   are those of the entry (the parameters kept). Let [after_rebuild]
   give [Q] on return for every rebuilt term that reads as a term [e']
   that is a rebuilding of [ac_m] under [tenv] and
   [answers_dropping k (Some mask) (answers_through k params metadata
   handler after)] (an exit by [k] is answered, with the values that
   the mask keeps, as the handler leaves from it, under two guards),
   where [e'] is [FlambdaApplySpec.let_params] over the parameters
   that [own_mask] keeps of the kept arguments, and for every
   accumulator whose upwards environment and creation accumulator are
   those of [uacc] and whose free names are [names] and those of [e'].
   Then [rebuild_apply_cont] gives [Q] on return. Nothing says that
   [after_rebuild] is called, nor anything of a run that fails.
   [rebuilt_under] IS RELATIVE TO THE ANSWERS and to starts with
   [good], with closed static code and in range; it is not by itself
   that [e'] refines [ac_m] (SimplifyApplyContUpSpec.v says what more a
   refinement asks).

   TWO PREMISES THAT SIMPLIFY'S TEXT DOES NOT CHECK, shown in the
   statement, as in SimplifyApplyContInlineSpec.v: the parameters are
   DISTINCT, and NO PARAMETER THAT HAS ITS [Let] IS FREE IN A KEPT
   ARGUMENT THAT HAS ONE. The cold case is covered.

   PLACES WHERE THE TEXT STOPS: a mask of another length than the
   arguments, and parameters and kept arguments of two lengths (fatal
   errors), covered VACUOUSLY; a trap action after the clearing of a
   demoted one (an assertion), which cannot arise under the statement,
   which asks no trap action.

   NOT COVERED, each by a premise of the statement: a use that the
   specialisation map sends to another continuation; a continuation
   with a shortcut; a rewrite that adds parameters or uses one as an
   invariant, or that records for a use a non-empty or invalid entry
   of extra arguments; an accumulator that does not rebuild terms.

   WHERE [rebuild_apply_cont] STOPS, nothing is said ("if it returns"):
   at the places above; at the fatal error of a continuation that the
   environment does not know; at an exception of a declared function
   that it calls. NOT SAID: that it returns. The limits of every
   theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   ON RUNS: reach not shown (no run of Simplify on a term in which all
   its premises hold together is recorded). On runs of Simplify on the
   tree's test units, the premises that a run decides hold together on
   2335 of 5433 checked calls (a count outside this tree: version 10
   of the table of reach, row "rebuild_ac_dropped_inlined"), that the
   rewrite reads as a mask decided for every use that the rewrite
   records; [uacc_names] is decided in part only, and [uacc_rebuilds],
   that the parameters are distinct, that the kept arguments are not
   captured, [application_starts], [answers_stable], that the handler
   is rebuilt under [after] ([rebuilt_under]), what is asked of
   [after_rebuild] and of [Q] for every state, and the claims of the
   groups of contracts (among them [inline_terms] of
   SimplifyExprInlineContractsSpec.v, on the functions of the
   compiler's terms, names and lists; no field of it is on
   [Simple.equal]), [create_simple_is_simple] and
   [simple_equal_is_equality] are decided by no run.

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes
   [simple_equal_is_equality] (SimplifyExprInlineContractsSpec.v) for
   every pair of simples. At 64 bits, two poisons of kind Value made
   with different strings in one ordinary returning public-call
   history have distinct identifiers. If the fixed reading covers both
   at the comparison state as [Const (Poison Value)], the claim fails.
   The history starts at a valid initialized constant table
   with fewer than 2^30 entries (an empty table suffices). A reading
   outside this coverage is not classified by this entry. The
   conditional theorem remains proved; this is not a demonstrated
   failing compilation. See README.md, the section CLAIMS THAT DO NOT
   HOLD OF THE COMPILER, the entry THE EQUALITY OF SIMPLES THAT READ AS
   POISON.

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
   public-call history. This earlier witness is not the one by which the
   statement is now counted.

   The proofs are in SimplifyApplyContDropInlineProofs.v. The statement
   takes the form of those of SimplifyApplyContInlineSpec.v and
   SimplifyApplyContDropSpec.v. It was written from Simplify's Rocq
   text, which it names; no implementation of the compiler is written
   out in it. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaMapSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec FlambdaApplySpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Rebuilt_expr Simple Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import
  FlambdaPortIntArithOtherSideResultSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprInlineContractsSpec
  SimplifyExprRewriteContractsSpec.
Import ListNotations.

Definition rebuild_ac_dropped_inlined_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    inline_texts X -> inline_terms R X U I -> create_simple_is_simple ->
    simple_equal_is_equality R ->
    rewrites R X W ->
    forall (good good' : FlambdaTypingEnv.Typing_env.t ->
                         FlambdaValueSpec.static_env ->
                         FlambdaSemanticsSpec.env -> Prop)
      (tenv target_env : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
      (params : list FlambdaModel.variable)
      (metadata : FlambdaModel.handler_metadata)
      (handler handler' : FlambdaModel.expr)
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
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_mask X W uacc (fst (fst (ac_parts X ac))) mask ->
      inlined_to X U I uacc (fst (fst (ac_parts X ac))) params
        (FlambdaModel.hm_params_kinds metadata) handler' ->
      uacc_rebuilds X I uacc ->
      FlambdaMapSpec.distinct params = true ->
      (forall args_m : list FlambdaModel.simple,
         Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
           args_m ->
         forall x : FlambdaModel.variable,
           In x (FlambdaUnusedParamsSpec.keep (own_mask params args_m) params)
           -> ~ FlambdaNominalSpec.var_free_in_simples x
                  (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                     args_m)) ->
      FlambdaModelExitsSpec.application_starts good good' params metadata
        tenv (FlambdaUnusedParamsSpec.keep mask (FlambdaModel.ac_args ac_m))
        target_env ->
      FlambdaModelExitsSpec.answers_stable params after ->
      FlambdaModelExitsSpec.rebuilt_under good' target_env after handler
        handler' ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaModel.ac_continuation ac_m) (Some mask)
              (FlambdaModelExitsSpec.answers_through
                 (FlambdaModel.ac_continuation ac_m) params metadata handler
                 after))
           (FlambdaModel.Apply_cont ac_m) e' ->
         (exists args_m : list FlambdaModel.simple,
            Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
              args_m
            /\ e'
               = FlambdaApplySpec.let_params
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      params)
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      (FlambdaModel.hm_params_kinds metadata))
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      args_m)
                   handler') ->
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

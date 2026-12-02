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


(* (U) THE WAY UP OF AN [Apply_cont], FOURTH UNIT: THE HANDLER INLINED
   AT ITS ONE USE. The statement of [rebuild_apply_cont] of Simplify
   (Simplify_apply_cont_expr.v) where the upwards environment holds the
   continuation as [Linearly_used_and_inlinable] ("one use" is that
   classification, stored by Simplify; no count of uses is proved
   here): Simplify puts the rebuilt handler in the place of the
   application, under a [Let] of each parameter to its argument
   (inline_linearly_used_continuation, with [EB.make_new_let_bindings]),
   and none where the argument is the variable of that same
   parameter.

   Under the readings (SimplifyExprInlineReadingsSpec.v and the files
   that it continues), the groups of contracts (among them
   [inline_terms] of SimplifyExprInlineContractsSpec.v, on the
   functions of the compiler's terms, names and lists; no field of it
   is on [Simple.equal]), the claims
   [create_simple_is_simple] (FlambdaPortIntArithOtherSideResultSpec.v)
   and [simple_equal_is_equality] (SimplifyExprInlineContractsSpec.v)
   and ALL the premises that the statement shows: let Simplify's data
   describe the model's [ac_m] under [tenv] (SimplifyExprReadingsSpec.v,
   [apply_cont_described]); let the upwards environment hold for its
   continuation a handler to inline whose parameters read as [params],
   with the kinds of the metadata [metadata], and whose rebuilt handler
   reads as [handler'], with its free names ([inlined_to]); let
   [handler'] be a rebuilding of the model's [handler] under
   [target_env] and [after], where the application starts
   [target_env] ([application_starts]) and [after] says the same at
   the variables of the handler ([answers_stable]). Let [after_rebuild]
   give [Q] on return for every rebuilt term that reads as a term [e']
   that is a rebuilding of [ac_m] under [tenv] and
   [answers_through k params metadata handler after]
   (FlambdaModelExitsSpec.v: an exit by [k] is answered as the handler
   leaves from it, under two guards), where [e'] is
   [FlambdaApplySpec.let_params] over the parameters that [own_mask]
   keeps, and for every accumulator whose upwards environment and
   creation accumulator are those of [uacc] and whose free names are
   [names] and those of [e']. Then [rebuild_apply_cont] gives [Q] on
   return. Nothing says that [after_rebuild] is called, nor anything of
   a run that fails. [rebuilt_under] IS RELATIVE TO THE ANSWERS and to
   starts with [good], with closed static code and in range; it is not
   by itself that [e'] refines [ac_m] (SimplifyApplyContUpSpec.v says
   what more a refinement asks).

   TWO PREMISES THAT SIMPLIFY'S TEXT DOES NOT CHECK, shown in the
   statement: the parameters are DISTINCT ([FlambdaMapSpec.distinct]),
   and NO PARAMETER THAT HAS ITS [Let] IS FREE IN AN ARGUMENT THAT HAS
   ONE. Both rest on the names of a term being bound once, which
   nothing proves here. The mask, the lengths and the shape of the
   term are what the proof gets from the text. The cold case is
   covered: [RE.mark_as_cold] keeps the term ([re_mark_as_cold]).

   TWO PLACES WHERE THE TEXT STOPS: where the parameters and the
   arguments are of two lengths, the text stops with a fatal error;
   where the application has a trap action after
   [clear_demoted_trap_action_and_patch_unused_exn_bucket], it stops at
   an assertion. The first is not excluded by a premise: such inputs
   are inputs of the theorem, which covers them VACUOUSLY (the text
   does not return there, and "if it returns" says nothing). The
   second cannot arise under the statement, which asks no trap action
   of [ac_m] (a premise), so that the clearing leaves the application
   as it is.

   NOT COVERED, each by a premise of the statement: a use that the
   specialisation map sends to another continuation; a continuation
   with a shortcut or a rewrite of its arguments; an accumulator that
   does not rebuild terms ([uacc_rebuilds]).

   WHERE [rebuild_apply_cont] STOPS, nothing is said ("if it returns"):
   at the places above; at the fatal error of a continuation that
   the environment does not know; at an exception of a declared
   function that it calls. NOT SAID: that it returns. The limits of
   every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   PATH LIMITATION: reaches no term that Simplify makes: the entry
   [Linearly_used_and_inlinable] is recorded only where the handler of
   a non-recursive [Let_cont] is rebuilt, after a rewrite is recorded
   for its continuation (Simplify_let_cont_expr.v, 1045 to 1048, then
   1065); this theorem asks no rewrite. (A reading of the named
   functions.)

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

   The proofs are in SimplifyApplyContInlineProofs.v. This file follows
   no file of the compiler. *)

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
From SimplifyPortAgainstModel Require Export SimplifyExprInlineContractsSpec.
Import ListNotations.

Definition rebuild_apply_cont_inlined_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    inline_texts X -> inline_terms R X U I -> create_simple_is_simple ->
    simple_equal_is_equality R ->
    forall (good good' : FlambdaTypingEnv.Typing_env.t ->
                         FlambdaValueSpec.static_env ->
                         FlambdaSemanticsSpec.env -> Prop)
      (tenv target_env : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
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
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = None ->
      inlined_to X U I uacc (fst (fst (ac_parts X ac))) params
        (FlambdaModel.hm_params_kinds metadata) handler' ->
      uacc_rebuilds X I uacc ->
      FlambdaMapSpec.distinct params = true ->
      (forall args_m : list FlambdaModel.simple,
         Forall2 (simple_reads R) args args_m ->
         forall x : FlambdaModel.variable,
           In x (FlambdaUnusedParamsSpec.keep (own_mask params args_m) params)
           -> ~ FlambdaNominalSpec.var_free_in_simples x
                  (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                     args_m)) ->
      FlambdaModelExitsSpec.application_starts good good' params metadata
        tenv (FlambdaModel.ac_args ac_m) target_env ->
      FlambdaModelExitsSpec.answers_stable params after ->
      FlambdaModelExitsSpec.rebuilt_under good' target_env after handler
        handler' ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_through
              (FlambdaModel.ac_continuation ac_m) params metadata handler
              after)
           (FlambdaModel.Apply_cont ac_m) e' ->
         (exists args_m : list FlambdaModel.simple,
            Forall2 (simple_reads R) args args_m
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

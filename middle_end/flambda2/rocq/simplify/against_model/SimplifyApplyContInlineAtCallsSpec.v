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


(* CR mshinwell: [own_arguments_calls] asks, for each parameter and
   argument of two lists in their order, two calls of the text of
   [inline_linearly_used_continuation] (Simplify_apply_cont_expr.v 77
   and 78, in the function given to [ListLabels.map2] at 72;
   simplify/simplify_apply_cont_expr.ml 48, in the map of 43) one
   after another, in the order of that text: [Simple.var] on the
   variable of the parameter, then [Simple.equal] on the argument and
   what that call answered. It is a predicate of these proofs (a nest
   of [later_ok], over [own_argument_calls] of
   SimplifySimpleEqualCallsPortSpec.v), and not a transcription of
   that text as a function (PROVENANCE.md has the row). This file has
   the MIT header of an original file: are more credits owed? *)

(* The statements here, proved in SimplifyApplyContInlineAtCallsProofs.v,
   are about [inline_linearly_used_continuation] and [rebuild_apply_cont]
   (Simplify_apply_cont_expr.v), where the handler of a linearly used
   continuation is inlined at its use. README.md explains the terms reading,
   contract, model, Rocq text of Simplify, nest of premises on calls, states
   of record, anchored, [if_returns] and claim of text.

   The lemmas [inline_core] and [rebuild_ac_dropped_inlined_acc] assume the
   claim [simple_equal_is_equality] of SimplifyExprInlineContractsSpec.v:
   where [Simple.equal] on two simples with readings returns, it answers
   whether the readings are equal. README.md records that claim as not
   holding of the compiler, in its entry on the equality of simples whose
   readings are poison. [inline_at_calls_statement] and
   [rebuild_ac_dropped_inlined_at_calls_statement] are the statements of
   these lemmas (SimplifyApplyContInlineProofs.v and
   SimplifyApplyContUpCorrectProofs.v) at one fuel and one state of record,
   with the claim replaced by [listlabels_map2_text_claim] and a premise on
   the calls of [Simple.equal] that the text makes on the parameters and
   arguments of the inlined use. The calls of the text before those keep the
   states of record, as the proofs show. By
   [simple_equal_is_equality_gives_inlined_use_own_calls_statement], the
   claim gives the premise when every state has the reading of the claim.
   SimplifyApplyContUpAtCallsSpec.v uses these definitions for the way up of
   an [Apply_cont]. No function of the compiler is transcribed here. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaInlineSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Bound_parameters Continuation Continuation_in_env Cost_metrics
  Name_occurrences Rebuilt_expr Simple Simplify_common Upwards_acc Variable_.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithOtherSideResultSpec.
From SimplifyAgainstModel Require Export SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprUpContractsSpec SimplifyExprInlineReadingsSpec
  SimplifyExprInlineContractsSpec SimplifyExprRewriteReadingsSpec
  SimplifyExprRewriteContractsSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifySimpleEqualCallsPortSpec
  SimplifyListMap2TextSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The calls of the text on the pairs of an inlined use                  *)
(* ======================================================================== *)

(* [own_argument_calls] of each variable of [vs] and argument of [args], in
   order, each call asked at every later [ok] state that holds its inputs:
   anchored at [s0], then where [Simple.equal] on the pair before returned.
   It has the form of [fold_meets_calls] (SimplifyFoldMeetsStatesSpec.v). *)
Fixpoint own_arguments_calls (St : states) (Rs : ocaml_state -> readings)
    (vs : list Simplify.decl.Variable_.t)
    (args : list Simplify.decl.Simple.t) (s0 : ocaml_state)
    {struct vs} : Prop :=
  match vs, args with
  | v :: vs, arg :: args =>
    own_argument_calls St Rs arg v s0
    /\ later_ok St s0 v (Simplify.decl.Simple.var v)
         (fun _ t1 s1 =>
            later_ok St s1 (arg, t1) (Simplify.decl.Simple.equal arg t1)
              (fun _ _ s2 => own_arguments_calls St Rs vs args s2))
  | _, _ => True
  end.

(* Suppose an [ok] state holds [uacc] and [t], and the continuation of [t]
   has a linearly used, inlinable entry in [uacc]. The entry's parameter
   variables and [t]'s arguments must satisfy [own_arguments_calls] there.
   Apart from [simple_equal_is_equality_gives_inlined_use_own_calls_statement],
   which assumes [simple_equal_is_equality], no statement of this folder gives
   this premise of a run of the compiler. *)
Definition inlined_use_own_calls (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (I : inline_readings) : Prop :=
  forall (uacc : Simplify.decl.Upwards_acc.t)
    (t : Simplify.decl.Apply_cont_expr.t)
    (bp : Simplify.decl.Bound_parameters.t)
    (re : Simplify.decl.Rebuilt_expr.t)
    (fno : Simplify.decl.Name_occurrences.t)
    (cm : Simplify.decl.Cost_metrics.t) (s0 : ocaml_state),
    ok St s0 -> held St s0 (uacc, t) ->
    cont_in_env X uacc (fst (fst (ac_parts X t)))
    = Some (Simplify.decl.Continuation_in_env.Linearly_used_and_inlinable
              bp re fno cm) ->
    own_arguments_calls St Rs (map (bp_var I) (bps_list I bp))
      (snd (fst (ac_parts X t))) s0.

(* ======================================================================== *)
(* 2. From the claim, at a reading that is the same at each state           *)
(* ======================================================================== *)

(* The claim gives the premise where every state has the reading of the
   claim. *)
Definition simple_equal_is_equality_gives_inlined_use_own_calls_statement
    : Prop :=
  forall R : readings,
    simple_equal_is_equality R ->
    forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
      (I : inline_readings),
      (forall s : ocaml_state, Rs s = R) -> inlined_use_own_calls St Rs X I.

(* ======================================================================== *)
(* 3. The walk                                                              *)
(* ======================================================================== *)

(* Where the run returns, the two lists have the same length, the term
   answered has as reading the handler under a [Let] for each parameter whose
   argument is not its own variable, and the names its free variables. *)
Definition inline_at_calls_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings),
    apply_conts X -> up_texts X -> up_terms R X U -> inline_texts X ->
    inline_terms R X U I -> create_simple_is_simple ->
    listlabels_map2_text_claim ->
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (bp : Simplify.decl.Bound_parameters.t)
      (re : Simplify.decl.Rebuilt_expr.t)
      (fno : Simplify.decl.Name_occurrences.t)
      (cm : Simplify.decl.Cost_metrics.t)
      (t : Simplify.decl.Apply_cont_expr.t)
      (k3 : Simplify.decl.Continuation.t)
      (args3 : list Simplify.decl.Simple.t)
      (params : list variable) (handler' : expr) (args_m : list simple)
      (n : nat) (s : ocaml_state),
      ok (record_states starts) s ->
      held (record_states starts) s (uacc, bp, t) ->
      own_arguments_calls (record_states starts) (fun _ => R)
        (map (bp_var I) (bps_list I bp)) args3 s ->
      ac_parts X t = (k3, args3, None) ->
      Forall2 (simple_reads R) args3 args_m ->
      params_read I bp params ->
      rebuilt_reads X re handler' ->
      names_read U fno (free_variables_of_expr handler') ->
      uacc_rebuilds X I uacc ->
      wp
        (Simplify.Simplify_apply_cont_expr.inline_linearly_used_continuation
           uacc bp re fno cm t)
        (fun tr _ =>
           match tr with
           | T3 e _ no =>
             length params = length args_m
             /\ rebuilt_reads X e
                  (FlambdaInlineSpec.let_params
                     (keep (own_mask params args_m) params)
                     (keep (own_mask params args_m) (params_kinds I bp))
                     (keep (own_mask params args_m) args_m) handler')
             /\ names_read U no
                  (free_variables_of_expr
                     (FlambdaInlineSpec.let_params
                        (keep (own_mask params args_m) params)
                        (keep (own_mask params args_m) (params_kinds I bp))
                        (keep (own_mask params args_m) args_m) handler'))
           end)
        any_exn n s.

(* For a handler inlined at a use under a rewrite with the reading [mask]:
   if [after_rebuild] gives a result in [Q] wherever it returns on the inputs
   of its premise ([ac_acc_same] written out), so does [rebuild_apply_cont]
   from [s] at [n]. *)
Definition rebuild_ac_dropped_inlined_at_calls_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    inline_texts X -> inline_terms R X U I -> create_simple_is_simple ->
    inlined_use_own_calls (record_states starts) (fun _ => R) X I ->
    listlabels_map2_text_claim ->
    rewrites R X W ->
    forall (good good' : FlambdaTypingEnv.Typing_env.t ->
                         FlambdaValueSpec.static_env ->
                         FlambdaSemanticsStateSpec.env -> Prop)
      (tenv target_env : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
      (params : list FlambdaIdentifiers.variable)
      (metadata : FlambdaTermLanguage.handler_metadata)
      (handler handler' : FlambdaTermLanguage.expr)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop)
      (n : nat) (s : ocaml_state),
      ok (record_states starts) s ->
      held (record_states starts) s (args, id, ac, uacc) ->
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_mask X W uacc (fst (fst (ac_parts X ac))) mask ->
      inlined_to X U I uacc (fst (fst (ac_parts X ac))) params
        (FlambdaTermLanguage.hm_params_kinds metadata) handler' ->
      uacc_rebuilds X I uacc ->
      FlambdaContainerTypesSpec.distinct params = true ->
      (forall args_m : list FlambdaIdentifiers.simple,
         Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
           args_m ->
         forall x : FlambdaIdentifiers.variable,
           In x (FlambdaUnusedParamsSpec.keep (own_mask params args_m) params)
           -> ~ FlambdaFreeNamesRelationsSpec.var_free_in_simples x
                  (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                     args_m)) ->
      FlambdaModelExitsSpec.application_starts good good' params metadata
        tenv (FlambdaUnusedParamsSpec.keep mask (FlambdaApplyContExpr.ac_args ac_m))
        target_env ->
      FlambdaModelExitsSpec.answers_stable params after ->
      FlambdaModelExitsSpec.rebuilt_under good' target_env after handler
        handler' ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaApplyContExpr.ac_continuation ac_m) (Some mask)
              (FlambdaModelExitsSpec.answers_through
                 (FlambdaApplyContExpr.ac_continuation ac_m) params metadata handler
                 after))
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         (exists args_m : list FlambdaIdentifiers.simple,
            Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
              args_m
            /\ e'
               = FlambdaInlineSpec.let_params
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      params)
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      (FlambdaTermLanguage.hm_params_kinds metadata))
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      args_m)
                   handler') ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc')
         = Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc)
         /\ Simplify.env.Upwards_acc.flow_result (ua_text X uacc')
            = Simplify.env.Upwards_acc.flow_result (ua_text X uacc) ->
         if_returns (after_rebuild re uacc') Q) ->
      wp
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        (fun out _ => Q out) any_exn n s.

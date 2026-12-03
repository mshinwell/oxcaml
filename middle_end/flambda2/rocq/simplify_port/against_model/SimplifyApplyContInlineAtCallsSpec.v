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

(* THE HANDLER OF A CONTINUATION INLINED AT A USE, WITH THE EQUALITY OF
   SIMPLES ASKED AT THE CALLS OF THE USE ALONE: the walk of
   [inline_linearly_used_continuation] and of the text of
   [rebuild_apply_cont] before it (Simplify_apply_cont_expr.v), at one
   fuel and one state.

   THE TWO LAYERS. THIS FILE IS THE LAYER OF THE WALK. It names no
   case of the induction over a term. It has the nest
   [own_arguments_calls], the premise [inlined_use_own_calls], the
   statement that the claim gives the premise, and the two statements
   of the walk, [inline_at_calls_statement] and
   [rebuild_ac_dropped_inlined_at_calls_statement]. THE LAYER OF THE
   CASE is SimplifyApplyContUpAtCallsSpec.v: one statement,
   [simplify_apply_cont_up_at_calls_statement], which concludes the
   way up of an [Apply_cont] of the induction and takes what this
   file defines.

   WHAT IT ANSWERS. The claim [simple_equal_is_equality]
   (SimplifyExprInlineContractsSpec.v) says that [Simple.equal] of
   two simples that read is the equality of what they read as, OF
   EACH PAIR OF SIMPLES and in the form of all states. THAT CLAIM IS
   RECORDED AS NOT HOLDING OF THE COMPILER (README.md, the section
   CLAIMS THAT DO NOT HOLD OF THE COMPILER, the entry THE EQUALITY OF
   SIMPLES THAT READ AS POISON). Of the proofs of the text of
   Simplify, one lemma applies it: [inline_core]
   (SimplifyApplyContInlineProofs.v); each landed statement over
   that lemma takes it for that lemma. Where the
   handler of a continuation is inlined at a use, the text of
   [inline_linearly_used_continuation] (Simplify_apply_cont_expr.v 77
   and 78; simplify/simplify_apply_cont_expr.ml 48) calls
   [Simple.var] on the variable of a parameter and then
   [Simple.equal] on the argument and what that call answered, for
   each parameter. That lemma, and the lemma over it that the way up
   of an [Apply_cont] takes ([rebuild_ac_dropped_inlined_acc],
   SimplifyApplyContUpCorrectProofs.v), are in the form of all
   states. HERE EACH OF THE TWO IS STATED AT ONE FUEL AND ONE STATE
   with [ok] of the states of record that holds the inputs, AND THE
   CLAIM IS NOT TAKEN: what is asked of [Simple.equal] is asked AT
   THOSE CALLS, from the states of the run, as [own_argument_calls]
   (SimplifySimpleEqualCallsPortSpec.v) asks it. Each call of the
   text before the test is a call of the list of record
   (SimplifyTextCallsSpec.v) and keeps the states of record: the
   proofs show it, and no statement of this file takes a premise
   for it.

   WHAT IS HERE.
   - [own_arguments_calls]: THE CALLS OF THE TEXT ON THE PAIRS, ONE
     PAIR AFTER THE OTHER, from the state [s0]. For the variable of a
     parameter and an argument: [own_argument_calls] from [s0]; and
     where [Simple.var] returns and then [Simple.equal] returns, the
     same of the pairs after this one, from the state after.
   - [inlined_use_own_calls]: THE PREMISE. Of each [Apply_cont] whose
     continuation the environment of the accumulator has as linearly
     used and inlinable, with the parameters of that entry, and from
     each state with [ok] that holds the accumulator and the
     [Apply_cont]: the calls on the variables of the parameters and
     the arguments are as [own_arguments_calls] asks.
   - [simple_equal_is_equality_gives_inlined_use_own_calls_statement]:
     at a reading that is the same at each state, the claim gives the
     premise.
   - [inline_at_calls_statement]: what the lemma [inline_core]
     concludes of [inline_linearly_used_continuation], at one fuel
     and one state with [ok] that holds the accumulator, the
     parameters and the [Apply_cont], where the calls on the pairs
     are, from that state, as [own_arguments_calls] asks at the one
     reading. It takes the claim of text [listlabels_map2_text_claim]
     (SimplifyListMap2TextSpec.v), and not [simple_equal_is_equality].
   - [rebuild_ac_dropped_inlined_at_calls_statement]: what the lemma
     [rebuild_ac_dropped_inlined_acc] says of the text of
     [rebuild_apply_cont] where the handler is inlined at the use
     under a rewrite that reads as a mask, at one fuel and one state
     with [ok] that holds the arguments, the rewrite id, the
     [Apply_cont] and the accumulator. It takes the premise
     [inlined_use_own_calls] at the states of record and at the one
     reading, and the claim of text, in the place of
     [simple_equal_is_equality R]. [ac_acc_same] of that file is
     written out.
   The statements are proved in SimplifyApplyContInlineAtCallsProofs.v.

   WHAT THE PREMISE SAYS OF A RUN, IN THE WORDS OF ITS DEFINITION.
   Take an accumulator [uacc] and an [Apply_cont] [t], and a state
   [s0] with [ok] of the record of states that holds the two. Where
   the reading [X] gives, for the continuation of [t] in the
   environment of [uacc], an entry that is linearly used and
   inlinable with the parameters [bp]: for the variable [v] of the
   parameter in front and the argument [arg] in front,
   [own_argument_calls] from [s0] (at each state with [ok] that
   stays from [s0] and holds [v], WHERE THE RUN OF THE CALL
   [Simple.var v] FROM THAT STATE RETURNS a simple, the call of
   [Simple.equal] on [arg] and that simple, from the state after,
   answers [true] exactly where [arg] reads as the variable that
   the simple reads as; the head of
   SimplifySimpleEqualCallsPortSpec.v says it in full). And where
   those two calls return, the same of the variable and the argument
   after them, from the state at which [Simple.equal] returned; and
   so on to the end of the shorter list. The variables are those
   that the reading [I] gives for the parameters ([bp_var] of each
   element of [bps_list]); the arguments are those that [X] reads
   in [t] ([ac_parts]). [t] is the [Apply_cont] that the text gives
   to [inline_linearly_used_continuation]: the one of the use after
   its rewrite. NOTHING IS ASKED where a call raises or is out of
   fuel, nor of a call between the pairs.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known. Of
   [own_argument_calls]: the head of
   SimplifySimpleEqualCallsPortSpec.v, at the words WHAT MAY NOT HOLD
   OF A CALL OF THE COMPILER. Of the claim of text: the head of
   SimplifyListMap2TextSpec.v, at the words of this paragraph. Of
   the groups that the two statements of the walk take, as the
   landed lemmas take them, this file says nothing. No sentence of
   this file says what the model shows.

   TESTED: NOT YET, of the premise as it is stated here. The head of
   SimplifySimpleEqualCallsPortSpec.v says what a count at the call
   could be.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows the premise of a
      call of the compiler.
   2. THE PREMISE IS OF EACH ACCUMULATOR, EACH [Apply_cont] AND EACH
      STATE AS ITS DEFINITION SAYS, and not of the uses of a run
      only; and [later_ok] asks each call at EACH state with [ok]
      that stays from its anchor and holds the inputs.
   3. ONE READING, THE SAME AT EACH STATE, as in the landed lemmas.
      The other premises of the two statements of the walk are the
      landed groups, in the form of all states: the statements are
      in the form of the states for the premise on the calls only.
   4. THE STATES ARE THE STATES OF RECORD ([record_states starts]),
      and no other record of states: that each call before the test
      keeps the states is shown of the list of record.
   5. WHAT THE FUNCTION GIVEN AT THE END DOES
      ([after_rebuild]) is asked in the form of all states, as the
      landed lemma asks it.
   6. NOTHING HERE CHANGES A STATEMENT THAT TAKES THE CLAIM.

   WHERE THE TEXT IS FROM. [inline_at_calls_statement] is the text of
   the statement of the lemma [inline_core], and
   [rebuild_ac_dropped_inlined_at_calls_statement] the text of the
   statement of the lemma [rebuild_ac_dropped_inlined_acc], each
   with the changes said above. [own_arguments_calls] has the shape
   of [fold_meets_calls] (SimplifyFoldMeetsStatesSpec.v); the calls
   that it asks are the two calls of the text that
   [own_argument_calls] asks, of each pair in the order of the two
   lists.
   No function of the compiler is transcribed here. The calls asked
   by [own_arguments_calls] have the order of Simplify's Rocq text
   for each pair, visited in list order, as the CR above says. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec FlambdaMapSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaApplySpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Bound_parameters Continuation Continuation_in_env Cost_metrics
  Name_occurrences Rebuilt_expr Simple Simplify_common Upwards_acc Variable_.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithOtherSideResultSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprReadingsSpec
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

(* THE CALLS OF THE TEXT ON THE PAIRS, ONE PAIR AFTER THE OTHER, from
   the state [s0]: of the variables [vs] of the parameters and the
   arguments [args]. For the variable and the argument in front,
   [own_argument_calls] from [s0]; and where [Simple.var] returns and
   then [Simple.equal] returns, the same of the two rests, from the
   state after. A PREMISE ON THE CALLS OF A STATEMENT, AND NO CLAIM
   OF A GROUP. *)
(* ASSUMED where a statement takes it. Not shown. *)
Fixpoint own_arguments_calls (St : states) (Rs : ocaml_state -> readings)
    (vs : list SimplifyPort.decl.Variable_.t)
    (args : list SimplifyPort.decl.Simple.t) (s0 : ocaml_state)
    {struct vs} : Prop :=
  match vs, args with
  | v :: vs, arg :: args =>
    own_argument_calls St Rs arg v s0
    /\ later_ok St s0 v (SimplifyPort.decl.Simple.var v)
         (fun _ t1 s1 =>
            later_ok St s1 (arg, t1) (SimplifyPort.decl.Simple.equal arg t1)
              (fun _ _ s2 => own_arguments_calls St Rs vs args s2))
  | _, _ => True
  end.

(* THE PREMISE: of each [Apply_cont] [t] whose continuation the
   environment of [uacc] has as linearly used and inlinable, with the
   parameters [bp] of that entry, from each state with [ok] that
   holds [uacc] and [t], the calls on the variables of [bp] and the
   arguments of [t]. *)
(* ASSUMED where a statement takes it. Tested: not yet (the head of
   this file). *)
Definition inlined_use_own_calls (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (I : inline_readings) : Prop :=
  forall (uacc : SimplifyPort.decl.Upwards_acc.t)
    (t : SimplifyPort.decl.Apply_cont_expr.t)
    (bp : SimplifyPort.decl.Bound_parameters.t)
    (re : SimplifyPort.decl.Rebuilt_expr.t)
    (fno : SimplifyPort.decl.Name_occurrences.t)
    (cm : SimplifyPort.decl.Cost_metrics.t) (s0 : ocaml_state),
    ok St s0 -> held St s0 (uacc, t) ->
    cont_in_env X uacc (fst (fst (ac_parts X t)))
    = Some (SimplifyPort.decl.Continuation_in_env.Linearly_used_and_inlinable
              bp re fno cm) ->
    own_arguments_calls St Rs (map (bp_var I) (bps_list I bp))
      (snd (fst (ac_parts X t))) s0.

(* ======================================================================== *)
(* 2. From the claim, at a reading that is the same at each state           *)
(* ======================================================================== *)

(* THE CLAIM [simple_equal_is_equality] GIVES THE PREMISE, where the
   reading of each state is the reading of the claim. *)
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

(* [inline_linearly_used_continuation] AT ONE FUEL AND ONE STATE: from
   a state with [ok] of the states of record that holds the
   accumulator, the parameters and the [Apply_cont], where the calls
   on the pairs are from that state as [own_arguments_calls] asks,
   where the run returns: what the lemma [inline_core] concludes (the
   lists of the parameters and of the arguments have one length; the
   term answered reads as the [Let]s of the parameters that are not
   their own arguments, around the handler; the names answered read
   as the free variables of that term). *)
Definition inline_at_calls_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings),
    apply_conts X -> up_texts X -> up_terms R X U -> inline_texts X ->
    inline_terms R X U I -> create_simple_is_simple ->
    listlabels_map2_text_claim ->
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (bp : SimplifyPort.decl.Bound_parameters.t)
      (re : SimplifyPort.decl.Rebuilt_expr.t)
      (fno : SimplifyPort.decl.Name_occurrences.t)
      (cm : SimplifyPort.decl.Cost_metrics.t)
      (t : SimplifyPort.decl.Apply_cont_expr.t)
      (k3 : SimplifyPort.decl.Continuation.t)
      (args3 : list SimplifyPort.decl.Simple.t)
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
        (SimplifyPort.Simplify_apply_cont_expr.inline_linearly_used_continuation
           uacc bp re fno cm t)
        (fun tr _ =>
           match tr with
           | T3 e _ no =>
             length params = length args_m
             /\ rebuilt_reads X e
                  (FlambdaApplySpec.let_params
                     (keep (own_mask params args_m) params)
                     (keep (own_mask params args_m) (params_kinds I bp))
                     (keep (own_mask params args_m) args_m) handler')
             /\ names_read U no
                  (free_variables_of_expr
                     (FlambdaApplySpec.let_params
                        (keep (own_mask params args_m) params)
                        (keep (own_mask params args_m) (params_kinds I bp))
                        (keep (own_mask params args_m) args_m) handler'))
           end)
        any_exn n s.

(* THE TEXT OF [rebuild_apply_cont] WHERE THE HANDLER IS INLINED AT THE
   USE UNDER A REWRITE THAT READS AS A MASK, AT ONE FUEL AND ONE STATE:
   the statement of the lemma [rebuild_ac_dropped_inlined_acc], from a
   state with [ok] of the states of record that holds the arguments,
   the rewrite id, the [Apply_cont] and the accumulator. *)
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
           -> Prop)
      (n : nat) (s : ocaml_state),
      ok (record_states starts) s ->
      held (record_states starts) s (args, id, ac, uacc) ->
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
         SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
         /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
            = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc) ->
         if_returns (after_rebuild re uacc') Q) ->
      wp
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        (fun out _ => Q out) any_exn n s.

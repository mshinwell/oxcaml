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


(* The theorem here, proved in SimplifyExprCorrectAtOneReadingProofs.v, is
   about [simplify_expr] and [rebuild_expr]. README.md explains the terms
   reading, contract, the way down and the way up, the induction over a
   term, walk and keeps the states.

   [simplify_expr_correct_statement] (SimplifyExprCorrectSpec.v) takes its
   sixteen case premises at a family of readings (a reading at each state);
   each case has a theorem of its own. This theorem takes one reading of
   each of [R], [X], [S], [G], [U], [W] and [I], the same at every state.
   From the premises of the sixteen case theorems at that family, it
   concludes the way down and the way up at every fuel ([correct_both_at]).
   At such a family the proof gives the laws by which a reading follows the
   states, except the field [variable_type_held] of [readings_follow],
   which is a premise here ([variable_type_held_at]).

   The theorem assumes four groups of premises: (i) the groups of claims
   about the compiler that the case theorems take, at the one reading;
   (ii) the laws of what a state holds; (iii) the walks owed of an
   [Apply_cont] and a [Switch], and three claims that calls made for a
   [Let_cont] keep the states when they return; (iv) the premises on
   [good], including that [use_good] gives [good].

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Name Bound_var Downwards_acc Flambda2_types.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2 Require FlambdaValueSpec FlambdaSemanticsSpec.
From SimplifyAgainstModel Require SimplifyExprContractsSpec
  SimplifyAccumulatorContractsSpec SimplifySimpleContractsSpec
  SimplifyTypingEnvContractsSpec SimplifySwitchContractsSpec
  SimplifyContractsSpec SimplifyExprUpContractsSpec
  SimplifySwitchUpContractsSpec SimplifySwitchMergeContractsSpec
  SimplifyExprRewriteContractsSpec SimplifySwitchKeptContractsSpec
  SimplifyExprInlineContractsSpec FlambdaPortIntArithOtherSideResultSpec
  SimplifyApplyContExtraSpec SimplifyApplyContExtraLetSpec
  SimplifyExprFormsSpec SimplifyLetDownSpec SimplifyLetRebuildSpec
  SimplifyLetStaticCaseSpec SimplifyLetContDownSpec
  SimplifyLetContRecursiveDownSpec SimplifyLetContRebuildCallsSpec
  SimplifyLetContRecursiveRebuildCallsSpec
  SimplifyLetContRecursiveCallsSpec SimplifyLetContToHandlerTraceSpec
  SimplifyLetContToKeptHandlerTraceSpec SimplifyJoinUseEnvSpec
  SimplifyApplyContSpec SimplifyStatesSpec SimplifyLetCorrectSpec
  SimplifyApplyCorrectSpec SimplifyApplyUpCorrectSpec
  SimplifyApplyContUpCorrectSpec SimplifySwitchCorrectSpec
  SimplifySwitchUpCorrectSpec SimplifyInvalidCorrectSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.

(* The field [variable_type_held] of [readings_follow] at one reading [R]:
   at a state with [ok] that holds an accumulator and a variable, the type
   that [R] gives the variable in that accumulator is held. *)
Definition variable_type_held_at (St : states) (R : readings) : Prop :=
  forall (s : ocaml_state) (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t)
    (ty : Simplify.decl.Flambda2_types.t),
    ok St s -> held St s (dacc, x) ->
    type_of_variable R dacc x = Some ty -> held St s ty.

(* CR-someday mshinwell: [simplify_expr_correct_at_one_reading_statement]
   has no instance: no definition of this folder gives the readings that it
   takes. *)
Definition simplify_expr_correct_at_one_reading_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (G : SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name),
    (* (i) The groups of claims about the compiler, at the one reading. *)
    SimplifyExprContractsSpec.texts X -> SimplifyExprContractsSpec.cmaps X ->
    SimplifyExprContractsSpec.apply_conts X ->
    SimplifyExprContractsSpec.simplified X ->
    SimplifyAccumulatorContractsSpec.accumulator R ->
    SimplifySimpleContractsSpec.simples R ->
    SimplifyExprContractsSpec.library ->
    SimplifyTypingEnvContractsSpec.environments R name_of
      (SimplifyExprReadingsSpec.subkind_of X) ->
    SimplifySwitchContractsSpec.switches R X S ->
    SimplifyContractsSpec.lists ->
    SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    SimplifySwitchMergeContractsSpec.merges_up R X U ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifySwitchKeptContractsSpec.kepts W ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    FlambdaPortIntArithOtherSideResultSpec.create_simple_is_simple ->
    SimplifyExprInlineContractsSpec.simple_equal_is_equality R ->
    SimplifyApplyContExtraSpec.lists_extra ->
    (forall s : ocaml_state,
       SimplifyApplyContExtraLetSpec.extra_let_texts X U I (PRp s) (PRt s)) ->
    SimplifyApplyContUpCorrectSpec.apply_cont_up_texts X ->
    SimplifySwitchCorrectSpec.text_simplify_switch ->
    SimplifySwitchUpCorrectSpec.text_rebuild_switch ->
    SimplifyLetDownSpec.let_texts X -> SimplifyLetDownSpec.let_results X ->
    SimplifyLetCorrectSpec.let_run_claims (record_states starts) ->
    SimplifyLetRebuildSpec.let_rebuild_claims R X U I ->
    SimplifyLetCorrectSpec.let_up_claims (record_states starts) X U I ->
    SimplifyLetStaticCaseSpec.let_static_up_claims (record_states starts) X U
      G ->
    SimplifyExprFormsSpec.simplified_eliminator X ->
    SimplifyLetContDownSpec.let_cont_text (record_states starts) ->
    SimplifyLetContRecursiveDownSpec.let_cont_rec_text (record_states starts) ->
    SimplifyLetContRebuildCallsSpec.let_cont_eliminators ->
    SimplifyLetContRebuildCallsSpec.rebuild_let_cont_text ->
    SimplifyLetContRecursiveRebuildCallsSpec.simplified_handler_made ->
    SimplifyLetContRecursiveCallsSpec.create_recursive_answers_constructor ->
    SimplifyApplyCorrectSpec.apply_kept_claims (record_states starts)
      (fun _ => R) (fun _ => X) ->
    SimplifyApplyCorrectSpec.call_results_typed (record_states starts)
      (fun _ => R) (fun _ => X) ->
    SimplifyApplyUpCorrectSpec.apply_up_claims (record_states starts) R X U W ->
    SimplifyInvalidCorrectSpec.invalid_up_texts X ->
    (* (ii) The laws of what a state holds. *)
    variable_type_held_at (record_states starts) R ->
    SimplifyApplyContUpCorrectSpec.apply_cont_parts_held (record_states starts)
      X ->
    SimplifyInvalidCorrectSpec.invalid_parts_held (record_states starts)
      (fun _ => X) ->
    SimplifySwitchUpCorrectSpec.switch_parts_held (record_states starts) X ->
    SimplifyLetCorrectSpec.let_parts_held_law (record_states starts) X ->
    (* (iii) The walks owed, and what the three calls preserve on return. *)
    SimplifyApplyContUpCorrectSpec.rebuild_apply_cont_text_keeps starts ->
    SimplifySwitchCorrectSpec.switch_text_keeps starts ->
    SimplifySwitchUpCorrectSpec.rebuild_switch_text_keeps starts ->
    SimplifyLetContToHandlerTraceSpec.enter_flow_keeps (record_states starts) ->
    SimplifyLetContToHandlerTraceSpec.lifting_fold_keeps
      (record_states starts) ->
    SimplifyLetContToKeptHandlerTraceSpec.lifting_types_keep
      (record_states starts) ->
    (* (iv) The premises on [good]. *)
    SimplifyApplyContSpec.good_meet_valued good ->
    SimplifyApplyContSpec.good_kept_by_meets good ->
    SimplifyApplyCorrectSpec.good_declares_typed_fresh good ->
    (forall (tenv : FlambdaTypingEnv.Typing_env.t)
       (statics : FlambdaValueSpec.static_env)
       (valuation : FlambdaSemanticsStateSpec.env),
       SimplifyJoinUseEnvSpec.use_good tenv statics valuation ->
       good tenv statics valuation) ->
    (* CR-someday mshinwell: The conclusion requires [R], [X], [S], [G],
       [U], [W] and [I] to be the same at every state. A reading of a
       value that the compiler keeps in a table, such as a handle of a
       simple in the table of constants, may need the state. *)
    forall f : fuel,
      correct_both_at starts (fun _ => R) (fun _ => X) (fun _ => S)
        (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt
        good f.

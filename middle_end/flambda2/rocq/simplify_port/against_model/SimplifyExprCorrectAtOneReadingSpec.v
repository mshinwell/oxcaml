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


(* SIMPLIFY_EXPR IS CORRECT AT A FAMILY OF READINGS THAT IS CONSTANT IN
   [R], [X], [S], [G], [U], [W] AND [I]. THIS IS NOT AN INSTANCE: NO
   READING IS DEFINED HERE OR ANYWHERE IN THIS TREE. The statement
   [simplify_expr_correct_statement] (SimplifyExprCorrectSpec.v) takes
   its 16 premises at one family of readings; each case is proved, by a
   theorem of its own, at every family or at every family constant in
   some readings. This statement takes ONE reading of each of [R], [X],
   [S], [G], [U], [W] and [I], the same at every state, and any families
   [Iu], [Ps], [PRp] and [PRt]; and, from the premises of the 16 case
   theorems at that family, it gives what the induction gives: the two
   ways at every fuel ([correct_both_at]). Statement only; the proof is
   in SimplifyExprCorrectAtOneReadingProofs.v, by the 16 case theorems
   and [simplify_expr_correct].

   WHAT IS GAINED: that the 16 premises can be had TOGETHER, at one
   family, from the premises of the case theorems. WHAT IS NOT: that
   any reading exists of which the premises below are true of the
   compiler. A reading of a value that the compiler keeps in a table
   (a handle of a simple in the table of constants) may need the state.
   A COUNTEREXAMPLE TO FOUR CLAIMS OF GROUP (i) IS KNOWN, each under
   the coverage of its entry in the section "Claims that do not hold of
   the compiler" of the README: [type_simple_in_term] of [simples] (THE
   TYPE OF A SIMPLE); [equation_terms] and [meet_terms] of
   [environments] (AN EQUATION OR A MEET AFTER THE CURRENT UNIT
   CHANGES); and [simple_equal_is_equality] (THE EQUALITY OF SIMPLES
   THAT READ AS POISON: false at a fixed reading that covers two
   poisons at the state of the comparison). At a reading in the
   coverage of one of those entries this statement says nothing of the
   compiler.

   THE LAWS OF THE READINGS that the case theorems take of families
   (that a reading follows the states: [reading_follows] of the
   continuations, [uses_follow], [up_reads_follow], and four fields of
   [readings_follow]) each ask that what a reading gives at a later
   state equal, or follow from, what it gives at an earlier one; at a
   constant family the two are the same, so the proof gives them and
   they are not premises here. ONE FIELD OF [readings_follow] IS NOT:
   [variable_type_held], that the type the reading gives a variable of
   a held accumulator is held. It is a premise below, in group (ii), as
   [variable_type_held_at].

   THE PREMISES, in four groups. EACH IS ASSUMED WHERE THE STATEMENT
   TAKES IT; NONE IS PROVED HERE.
   (i) THE GROUPS OF CLAIMS ABOUT THE COMPILER, at the one reading: the
       contracts of the ways down and up of an [Apply_cont] and of a
       [Switch] ([texts], [cmaps], [apply_conts], [simplified],
       [accumulator], [simples], [library], [environments], [switches],
       [lists], [up_texts], [up_terms], [switches_up], [merges_up],
       [rewrites], [kepts], [inline_texts], [inline_terms],
       [create_simple_is_simple], [simple_equal_is_equality],
       [lists_extra], [extra_let_texts] at [PRp] and [PRt] of every
       state, [apply_cont_up_texts], [text_simplify_switch],
       [text_rebuild_switch]); of a [Let] and a [Let_static]
       ([let_texts], [let_results], [let_run_claims],
       [let_rebuild_claims], [let_up_claims], [let_static_up_claims],
       [simplified_eliminator]); of a [Let_cont] ([let_cont_text],
       [let_cont_rec_text], [let_cont_eliminators],
       [rebuild_let_cont_text], [simplified_handler_made],
       [create_recursive_answers_constructor]); of an [Apply]
       ([apply_kept_claims], [call_results_typed], [apply_up_claims]);
       of [Invalid] ([invalid_up_texts]).
   (ii) THE LAWS OF WHAT A STATE HOLDS: [variable_type_held_at],
       [apply_cont_parts_held], [invalid_parts_held],
       [switch_parts_held] and [let_parts_held_law].
   (iii) THE WALKS AND THE KEEPINGS STILL OWED: the walks
       [rebuild_apply_cont_text_keeps], [switch_text_keeps] and
       [rebuild_switch_text_keeps]; the keepings [enter_flow_keeps],
       [lifting_fold_keeps] and [lifting_types_keep] of the [Let_cont].
   (iv) THE PREMISES ON [good], the property of the exits that the
       caller chooses: [good_meet_valued], [good_kept_by_meets],
       [good_declares_typed_fresh], and that [use_good] gives [good].

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Name Bound_var Downwards_acc Flambda2_types.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2 Require FlambdaValueSpec FlambdaSemanticsSpec.
From SimplifyPortAgainstModel Require SimplifyExprContractsSpec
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
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.

(* THE FIELD [variable_type_held] OF [readings_follow], at one reading:
   at a state with [ok], the type that [R] gives a variable of a held
   accumulator is held. A LAW OF THE STATES, ASSUMED where the statement
   takes it. *)
Definition variable_type_held_at (St : states) (R : readings) : Prop :=
  forall (s : ocaml_state) (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (ty : SimplifyPort.decl.Flambda2_types.t),
    ok St s -> held St s (dacc, x) ->
    type_of_variable R dacc x = Some ty -> held St s ty.

Definition simplify_expr_correct_at_one_reading_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (G : SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name),
    (* (i) THE GROUPS OF CLAIMS ABOUT THE COMPILER, at the one reading. *)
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
    (* (ii) THE LAWS OF WHAT A STATE HOLDS. *)
    variable_type_held_at (record_states starts) R ->
    SimplifyApplyContUpCorrectSpec.apply_cont_parts_held (record_states starts)
      X ->
    SimplifyInvalidCorrectSpec.invalid_parts_held (record_states starts)
      (fun _ => X) ->
    SimplifySwitchUpCorrectSpec.switch_parts_held (record_states starts) X ->
    SimplifyLetCorrectSpec.let_parts_held_law (record_states starts) X ->
    (* (iii) THE WALKS AND THE KEEPINGS STILL OWED. *)
    SimplifyApplyContUpCorrectSpec.rebuild_apply_cont_text_keeps starts ->
    SimplifySwitchCorrectSpec.switch_text_keeps starts ->
    SimplifySwitchUpCorrectSpec.rebuild_switch_text_keeps starts ->
    SimplifyLetContToHandlerTraceSpec.enter_flow_keeps (record_states starts) ->
    SimplifyLetContToHandlerTraceSpec.lifting_fold_keeps
      (record_states starts) ->
    SimplifyLetContToKeptHandlerTraceSpec.lifting_types_keep
      (record_states starts) ->
    (* (iv) THE PREMISES ON [good]. *)
    SimplifyApplyContSpec.good_meet_valued good ->
    SimplifyApplyContSpec.good_kept_by_meets good ->
    SimplifyApplyCorrectSpec.good_declares_typed_fresh good ->
    (forall (tenv : FlambdaTypingEnv.Typing_env.t)
       (statics : FlambdaValueSpec.static_env)
       (valuation : FlambdaSemanticsSpec.env),
       SimplifyJoinUseEnvSpec.use_good tenv statics valuation ->
       good tenv statics valuation) ->
    forall f : fuel,
      correct_both_at starts (fun _ => R) (fun _ => X) (fun _ => S)
        (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt
        good f.

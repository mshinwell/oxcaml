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


(* The theorem here, proved in SimplifyApplyContUpAtCallsProofs.v, is the
   way up of an [Apply_cont] in the induction over a term: it concludes the
   premise [correct_up_case] of that induction at [is_apply_cont]
   (SimplifyExprCorrectSpec.v). README.md explains the terms reading,
   contract, way up, induction over a term, states of record, claim of text
   and walk owed.

   The statement is [simplify_apply_cont_up_correct_statement] of
   SimplifyApplyContUpCorrectSpec.v, with two premises in the place of the
   claim [simple_equal_is_equality R], to which README.md gives a
   counterexample for a reading that covers two poisons. The premises are:
   - [inlined_use_own_calls] (SimplifyApplyContInlineAtCallsSpec.v), with
     the reading [R] at every state. It takes every state of record with
     [ok] that holds an accumulator and an [Apply_cont] whose continuation
     the accumulator gives as linearly used and inlinable, and the
     parameters' variables and the arguments in pairs, in order. Of
     [Simple.var] on the variable, then [Simple.equal] on the argument and
     the simple answered, from each state with [ok] after the start or the
     previous return that holds their inputs, it asks: for every reading
     [a] of the argument and [Var x] of that simple, if [Simple.equal]
     returns, it answers [true] exactly when [a = Var x].
   - [listlabels_map2_text_claim] (SimplifyListMap2TextSpec.v): the
     declared [ListLabels.map2] runs as its text.
   The other premises and the conclusion are those of that statement. *)

From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Name.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifyExprInlineContractsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteContractsSpec FlambdaPortIntArithOtherSideResultSpec.
From Simplify.decl Require Apply_cont_rewrite_id Rebuilt_expr
  Removed_operations Simple Simplified_expr Simplify_apply_cont_expr
  Simplify_common Upwards_acc.
Require Simplify.Simplify_apply_cont_expr.
From SimplifyAgainstModel Require SimplifyApplyContExtraSpec
  SimplifyApplyContExtraLetSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec
  SimplifyApplyContUpCorrectSpec SimplifyApplyContInlineAtCallsSpec.

(* The statement [simplify_apply_cont_up_correct_statement], with
   [inlined_use_own_calls] and [listlabels_map2_text_claim] in the place of
   [simple_equal_is_equality R]. *)
Definition simplify_apply_cont_up_at_calls_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    cmaps X -> apply_conts X -> SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    FlambdaPortIntArithOtherSideResultSpec.create_simple_is_simple ->
    inlined_use_own_calls (record_states starts) (fun _ => R) X I ->
    listlabels_map2_text_claim ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifyApplyContExtraSpec.lists_extra ->
    (forall s : ocaml_state,
       SimplifyApplyContExtraLetSpec.extra_let_texts X U I (PRp s) (PRt s)) ->
    apply_cont_up_texts X ->
    apply_cont_parts_held (record_states starts) X ->
    rebuild_apply_cont_text_keeps starts ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_apply_cont.

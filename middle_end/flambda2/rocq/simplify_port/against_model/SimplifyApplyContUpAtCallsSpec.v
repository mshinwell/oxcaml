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


(* THE WAY UP OF AN [Apply_cont] OF THE INDUCTION OVER A TERM, WITH THE
   EQUALITY OF SIMPLES ASKED AT THE CALLS OF AN INLINED USE ALONE.

   THE TWO LAYERS. THIS FILE IS THE LAYER OF THE CASE: one statement,
   [simplify_apply_cont_up_at_calls_statement], which concludes the
   premise [correct_up_case] of the induction at [is_apply_cont]
   (SimplifyExprCorrectSpec.v). THE LAYER OF THE WALK is
   SimplifyApplyContInlineAtCallsSpec.v: the nest
   [own_arguments_calls], the premise [inlined_use_own_calls], and
   the statements of the walk of the text at one fuel and one state,
   which name no case of the induction. The proof of this statement
   takes the walk by [rebuild_ac_dropped_inlined_at_calls_statement]
   of that file.

   WHAT IT ANSWERS. [simplify_apply_cont_up_correct_statement]
   (SimplifyApplyContUpCorrectSpec.v) takes the claim
   [simple_equal_is_equality] (SimplifyExprInlineContractsSpec.v), OF
   EACH PAIR OF SIMPLES and in the form of all states; THAT CLAIM IS
   RECORDED AS NOT HOLDING OF THE COMPILER (README.md, the section
   CLAIMS THAT DO NOT HOLD OF THE COMPILER, the entry THE EQUALITY OF
   SIMPLES THAT READ AS POISON). HERE THE CLAIM IS NOT TAKEN: the
   statement is the text of that statement with, in the place of
   [simple_equal_is_equality R], the premise [inlined_use_own_calls]
   at the states of record and at the one reading [R], and the claim
   of text [listlabels_map2_text_claim] (SimplifyListMap2TextSpec.v).
   The same conclusion. The statement is proved in
   SimplifyApplyContUpAtCallsProofs.v.

   WHAT THE STATEMENT ASKS LESS AND WHAT IT ASKS MORE than
   [simplify_apply_cont_up_correct_statement]. NEITHER STATEMENT IS
   SAID TO FOLLOW FROM THE OTHER.
   LESS, of [Simple.equal]. ONE: only the calls of the text on the
   pairs of an inlined use, and not each pair of simples. TWO: only
   a simple given after that [Simple.var] answered and that reads as
   a variable. THREE: only the states with [ok] of the record that
   stay from the anchor and hold the inputs, and not all states.
   MORE. [listlabels_map2_text_claim]: the declared [ListLabels.map2]
   runs as its text. The landed statement takes of that function the
   field [listlabels_map2] of the group [inline_terms]; this
   statement takes the group whole too, and its proof does not use
   that field.
   THE SAME: each other premise, among them the walk owed
   [rebuild_apply_cont_text_keeps] and the law
   [apply_cont_parts_held]; the restriction ([R], [X], [S], [U], [W]
   and [I] of no state); the conclusion.

   WHAT THE PREMISE SAYS OF A RUN: the head of
   SimplifyApplyContInlineAtCallsSpec.v says it in the words of its
   definition.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known. Of the
   premise: the head of SimplifyApplyContInlineAtCallsSpec.v. Of the
   claim of text: the head of SimplifyListMap2TextSpec.v. The other
   premises are those of the landed statement: the head of
   SimplifyApplyContUpCorrectSpec.v says what each is; of whether
   they hold of the compiler this file says nothing. No sentence of
   this file says what the model shows.

   TESTED: NOT YET, of the premise as it is stated. Of the claim of
   text: the head of SimplifyListMap2TextSpec.v.

   THE LIMITS.
   1. THOSE OF THE PREMISE: the head of
      SimplifyApplyContInlineAtCallsSpec.v (a premise is not a fact;
      it is of each accumulator, each [Apply_cont] and each state as
      its definition says; one reading, the same at each state; the
      states of record).
   2. ONLY THE CASE OF THE INDUCTION. The two other statements over
      the lemma that uses the claim
      ([rebuild_apply_cont_inlined_statement],
      SimplifyApplyContInlineSpec.v;
      [rebuild_ac_dropped_inlined_statement],
      SimplifyApplyContDropInlineSpec.v) take the claim as before.
      NOTHING HERE CHANGES A STATEMENT THAT TAKES THE CLAIM.
   3. NOT USED by a file that was in the folder before this one.
      The induction over a term (SimplifyExprCorrectSpec.v) takes
      the way up of an [Apply_cont] as a premise ([correct_up_case]
      at [is_apply_cont]).
   4. THE WALK OWED IS STILL OWED: [rebuild_apply_cont_text_keeps] is
      a premise here as it is in the landed statement.

   WHERE THE TEXT IS FROM. The statement is the text of
   [simplify_apply_cont_up_correct_statement]
   (SimplifyApplyContUpCorrectSpec.v) with one premise out and two
   in.
   No function of the compiler is transcribed in this file. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Name.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifyExprInlineContractsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteContractsSpec FlambdaPortIntArithOtherSideResultSpec.
From SimplifyPort.decl Require Apply_cont_rewrite_id Rebuilt_expr
  Removed_operations Simple Simplified_expr Simplify_apply_cont_expr
  Simplify_common Upwards_acc.
Require SimplifyPort.Simplify_apply_cont_expr.
From SimplifyPortAgainstModel Require SimplifyApplyContExtraSpec
  SimplifyApplyContExtraLetSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec
  SimplifyApplyContUpCorrectSpec SimplifyApplyContInlineAtCallsSpec.

(* THE WAY UP OF AN [Apply_cont]: the statement
   [simplify_apply_cont_up_correct_statement] with the premise on the
   calls of an inlined use and the claim of text of [ListLabels.map2]
   in the place of [simple_equal_is_equality R]. *)
Definition simplify_apply_cont_up_at_calls_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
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

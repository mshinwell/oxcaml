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


(* This file states the way up of a [Switch] in the induction over a term:
   the premise [correct_up_case] at [is_switch], at the choice of
   SimplifyExprCorrectSpec.v and at every choice of the clauses at a direct
   call. The proofs are in SimplifySwitchUpCorrectProofs.v. README.md
   explains reading, contract, way up, choice, states of record and walk owed.

   At a simplified [Switch], [rebuild_expr] calls the declared
   [Simplify_switch_expr.rebuild_switch] with a continuation that notes the
   removed operations, marks the term cold when [is_cold] holds, and calls
   [after_rebuild]; by [text_rebuild_switch] the declared function runs as its
   text. Given the way up at smaller fuels, [correct_up_case] concludes [up_at]
   (SimplifyExprInductionSpec.v): if [rebuild_expr] returns from a state [s]
   of record with [ok] that satisfies [up_pre], including [asks_up_switch],
   then some state [s1] at or after [s] has [ok], and some rebuilt term and
   accumulator satisfy [up_post] there; given them, [after_rebuild] returns
   from [s1] the same result and final state at the same fuel. Among other
   things, [asks_up_switch] asks that the simplified expression be a [Switch]
   with nothing around it, and that no arm of the model have a trap action.

   The theorem assumes the groups of contracts that [rebuild_switch_kept]
   (SimplifySwitchKeptSpec.v) takes, and [simplified_eliminator] and
   [inline_terms]. It also assumes the claim [text_rebuild_switch], the law
   [switch_parts_held] and the walk owed [rebuild_switch_text_keeps]. [R],
   [X], [S], [U], [W] and [I] are the same at every state. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr.
From Simplify.decl Require Name Flambda Simplified_expr Simplify_common
  Simplify_switch_expr.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifySwitchMergeContractsSpec SimplifyExprRewriteContractsSpec
  SimplifySwitchKeptContractsSpec SimplifyExprInlineContractsSpec
  SimplifyExprUpContractsSpec SimplifyContractsSpec.
From Simplify.decl Require Rebuilt_expr Removed_operations
  Upwards_acc.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyAgainstModel Require SimplifyExprGeneralChoiceSpec.
(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The [after_rebuild] that returns the term and the accumulator that it is
   given. *)
Definition answer_pair_up : Simplify.decl.Simplify_common.after_rebuild :=
  fun re uacc => ret (re, uacc).

(* The declared [Simplify_switch_expr.rebuild_switch] runs as its text, for
   every [after_rebuild]. Text: Simplify_switch_expr.v 1251 to 1365; the
   original: simplify/simplify_switch_expr.ml 759 to 846 (rebuild_switch). *)
Definition text_rebuild_switch : Prop :=
  forall (data : Simplify.decl.Simplified_expr.simplified_switch_)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after_rebuild : Simplify.decl.Simplify_common.after_rebuild),
    runs_as_text
      (Simplify.decl.Simplify_switch_expr.rebuild_switch data uacc
         after_rebuild)
      (fun p => p)
      (Simplify.Simplify_switch_expr.rebuild_switch data uacc
         after_rebuild).

(* A law of the states: at a state with [ok], if [se_parts] gives a held
   simplified expression the terminator [Simplified_switch data] and the
   removed operations [removed], then [data] and [removed] are held. *)
Definition switch_parts_held (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (se : Simplify.decl.Simplified_expr.t)
    (lets : Simplify.decl.Simplified_expr.simplified_lets_and_let_conts_)
    (data : Simplify.decl.Simplified_expr.simplified_switch_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    ok St s -> held St s se ->
    se_parts X se
    = (lets, Simplify.decl.Simplified_expr.Simplified_switch data,
       removed, is_cold) ->
    held St s data /\ held St s removed.

(* The walk owed: from a state of record with [ok] that holds [data] and
   [uacc], if the text of [rebuild_switch] with [answer_pair_up] returns, the
   state after has [ok], holds the answer and what the state before held
   ([grows]), and comes after it. No statement gives it; the list of record
   has no entry for the calls in the text of [rebuild_switch] that take a
   function. *)
Definition rebuild_switch_text_keeps (starts : run_start -> Prop) : Prop :=
  forall (data : Simplify.decl.Simplified_expr.simplified_switch_)
    (uacc : Simplify.decl.Upwards_acc.t) (n : nat) (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s (data, uacc) ->
    wp (Simplify.Simplify_switch_expr.rebuild_switch data uacc
          answer_pair_up)
      (fun p s1 =>
         ok (record_states starts) s1
         /\ held (record_states starts) s1 p
         /\ grows (record_states starts) s s1
         /\ SimplifyStatesSpec.stays (record_states starts) s s1)
      any_exn n s.

Definition simplify_switch_up_correct_statement : Prop :=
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
    cmaps X -> apply_conts X -> SimplifyContractsSpec.lists ->
    SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchContractsSpec.switches R X S ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    SimplifySwitchMergeContractsSpec.merges_up R X U ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifySwitchKeptContractsSpec.kepts W ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    text_rebuild_switch ->
    switch_parts_held (record_states starts) X ->
    rebuild_switch_text_keeps starts ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_switch.

(* This is the statement above at every record [D] of clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises. At
   [D_none], which picks no call, it is the statement above. *)
Definition simplify_switch_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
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
    cmaps X -> apply_conts X -> SimplifyContractsSpec.lists ->
    SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchContractsSpec.switches R X S ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    SimplifySwitchMergeContractsSpec.merges_up R X U ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifySwitchKeptContractsSpec.kepts W ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    text_rebuild_switch ->
    switch_parts_held (record_states starts) X ->
    rebuild_switch_text_keeps starts ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_switch.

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


(* THE WAY UP OF A [Switch] OF THE INDUCTION OVER A TERM, AT THE ONE
   CHOICE (SimplifyExprCorrectSpec.v): the premise [correct_up_case] at
   [is_switch], AT READINGS OF NO STATE. Statement only; the proof is in
   SimplifySwitchUpCorrectProofs.v.

   IT ASSUMES [re_create_apply_cont] (of the landed group
   [up_terms]) AND [re_create_switch] (of the landed group
   [switches_up]), what [Rebuilt_expr.create_apply_cont] and
   [Rebuilt_expr.create_switch] answer read as, THROUGH THOSE GROUPS.
   With a [Pop] read with its raise kind ([trap_reads] of
   SimplifyExprReadingsSpec.v), each of those claims names one term of
   the model.

   At a simplified expression that is a [Switch] and nothing around it
   (the choice's [asks_up_switch] asks it: the [Switch] simplified to
   the [Apply_cont]
   of its one arm is shut out there), the text of [rebuild_expr] calls
   the declared [Simplify_switch_expr.rebuild_switch] with the
   continuation that notes the removed operations, marks the term cold
   where the expression is, and calls [after_rebuild]. The declared
   function runs as its text (the claim [text_rebuild_switch], NEW).
   What the text hands that continuation is what the landed
   [rebuild_switch_kept] says (the proof copies it to say also that the
   two fields that the choice's [the_acc_ok] reads are those of the
   accumulator given), the answers read through the choice's
   [answers_related] at its map of the handlers.
   THE PREMISES: the landed groups that [rebuild_switch_kept] takes
   ([cmaps], [apply_conts], [lists], [up_texts], [up_terms],
   [switches], [switches_up], [merges_up], [rewrites], [kepts]),
   [simplified_eliminator] and [inline_terms] (for [re_mark_as_cold]);
   what the run asks is the choice's [asks_up_switch]; and three new:
   - [text_rebuild_switch], A CLAIM ABOUT THE COMPILER, in the form of
     [text_simplify_switch];
   - [switch_parts_held], A LAW OF THE STATES, in the form of the
     invalid case's [invalid_parts_held]: the data of a held simplified
     [Switch] and its count of removed operations are held;
   - [rebuild_switch_text_keeps], A WALK OWED: the text with the
     [after_rebuild] that answers what it is given ([answer_pair_up])
     keeps the states of record, WHEN THE LIST OF RECORD HAS THE CALLS
     OF THE TEXT THAT TAKE A FUNCTION: [TI.Map.fold] at [rebuild_arm]
     (Simplify_switch_expr.v 1265 to 1266), [List.filter_map] at
     [recognize_mergeable_argument] (1276 to 1279), [List.for_all] at
     [enough_arms] (1285), and the local [rebuild_merged_switch] with
     [rebuild_mergeable_argument] and [run] (1328 to 1359; not taken
     where the merge fails, which the asks give).
   THE RESTRICTION: READINGS OF NO STATE, as of the way down
   (SimplifySwitchCorrectSpec.v).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
From SimplifyPort.decl Require Name Flambda Simplified_expr Simplify_common
  Simplify_switch_expr.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifySwitchMergeContractsSpec SimplifyExprRewriteContractsSpec
  SimplifySwitchKeptContractsSpec SimplifyExprInlineContractsSpec
  SimplifyExprUpContractsSpec SimplifyContractsSpec.
From SimplifyPort.decl Require Rebuilt_expr Removed_operations
  Upwards_acc.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.
(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The [after_rebuild] that answers what it is given. *)
Definition answer_pair_up : SimplifyPort.decl.Simplify_common.after_rebuild :=
  fun re uacc => ret (re, uacc).

(* THE CLAIM: the declared [Simplify_switch_expr.rebuild_switch] runs as
   its text, with every [after_rebuild]. *)
(* ASSUMED. Text: Simplify_switch_expr.v 1251 to 1368; the original:
   simplify/simplify_switch_expr.ml 763 to 846 (rebuild_switch).
   Not tested. *)
Definition text_rebuild_switch : Prop :=
  forall (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild),
    runs_as_text
      (SimplifyPort.decl.Simplify_switch_expr.rebuild_switch data uacc
         after_rebuild)
      (fun p => p)
      (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc
         after_rebuild).

(* THE PARTS THAT [se_parts] READS OF A HELD SIMPLIFIED [Switch] ARE
   HELD: its data and its count of removed operations. A LAW OF THE
   STATES, ASSUMED. *)
Definition switch_parts_held (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (se : SimplifyPort.decl.Simplified_expr.t)
    (lets : SimplifyPort.decl.Simplified_expr.simplified_lets_and_let_conts_)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    ok St s -> held St s se ->
    se_parts X se
    = (lets, SimplifyPort.decl.Simplified_expr.Simplified_switch data,
       removed, is_cold) ->
    held St s data /\ held St s removed.

(* THE WALK OWED: the text with [answer_pair_up] keeps the states of
   record (the state after holds what the state of the call held). *)
Definition rebuild_switch_text_keeps (starts : run_start -> Prop) : Prop :=
  forall (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
    (uacc : SimplifyPort.decl.Upwards_acc.t) (n : nat) (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s (data, uacc) ->
    wp (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc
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
      (fun _ => U) (fun _ => W) (fun _ => I) Iu good is_switch.

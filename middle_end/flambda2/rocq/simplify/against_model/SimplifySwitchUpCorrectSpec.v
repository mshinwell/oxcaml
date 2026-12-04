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


(* THE WAY UP OF A [Switch] OF THE INDUCTION OVER A TERM, AT THE ONE CHOICE
   (SimplifyExprCorrectSpec.v): the premise [correct_up_case] at
   [is_switch]. Below, the same at every choice of the clauses at a direct
   call. Statements only; the proofs are in SimplifySwitchUpCorrectProofs.v.

   THE READINGS. The statement gives [correct_up_case] the readings
   [R], [X], [S], [U], [W] and [I] at every state; [SU] is one reading
   too, which only [switches_up] takes; [Gs], [Iu], [Ps], [PRp] and
   [PRt] are families of the state, given as they are.

   WHAT THE RUN ASKS: the choice's [asks_up_switch]
   (SimplifyExprCorrectSpec.v): the simplified expression is a [Switch]
   and nothing around it, with data [data] (so the [Switch] simplified
   to the [Apply_cont] of its one arm is shut out); no arm of the model
   has a trap action; [arm_up_kept_ok] (SimplifySwitchKeptSpec.v) of
   each arm of the data; [merge_fails_kept] (the same file) of the
   data; and [rebuilds_terms] (SimplifySwitchUpSpec.v) of the
   accumulator. Of an arm whose [Apply_cont] goes to [k],
   [arm_up_kept_ok] asks four things:
   - no use of it is specialised: [specialised_to] of [k] and of the
     arm's rewrite identifier is [None];
   - [stays_kept] or [unreachable_kept] of [k] ([stays] or
     [stays_dropping] of some mask; [unreachable] or
     [unreachable_dropping] of some mask), which together ask, in full:
     [k] has no shortcut ([shortcut_of] of [k] is [None]); [k] has no
     rewrite ([rewrite_of] of [k] is [None]) or one that reads as a mask
     ([rewrite_mask]); and [k] is in the environment ([cont_in_env]) as
     [Non_inlinable_zero_arity], as [Non_inlinable_non_zero_arity], as
     [Toplevel_or_function_return_or_exn_continuation] or as
     [Invalid];
   - every mask that the rewrite of [k] reads as ([rewrite_mask]) has
     the length of the arguments of the arm's [Apply_cont] (of the
     masks that there are; not that there is one);
   - for every handler: where [k] is in the environment as
     [Non_inlinable_zero_arity] of [Known handler] ([cont_in_env]),
     [Rebuilt_expr.to_apply_cont] of that handler answers [None]
     wherever it returns (not that it returns, nor that it fails).
   [merge_fails_kept] asks: of the arms of the data ([ti_bindings]), in
   their order, kept where [stays_kept] holds of their continuation and
   dropped where it does not ([stays_kept_filtered]), where at least one
   is kept and all that are kept go to one continuation, of every list
   of arguments [args] of which [merge_args_kept] holds with those arms
   (each list that [arm_args_kept] gives of a kept arm has the length
   of [args]; and the bindings ([ti_bindings]) of each [j]-th map of
   [args] pair one by one with the kept arms, as many, each binding
   with the key of its arm and, as its value, an answer ([answer_of])
   of [find_all_aliases], in the arm's environment, of the [j]-th of
   some list that [arm_args_kept] gives of the arm), and of every
   machine width and every set of required names that the two getters
   may answer ([answer_of]): either some argument is one that
   [recognize_mergeable_argument] answers [None] for wherever it
   returns, or there are fewer than three such arms, there is an
   argument, and of each argument it answers, wherever it returns,
   [None], an affine argument or a lookup table. [rebuilds_terms]
   asks: wherever the text of [UA.are_rebuilding_terms] returns for the
   accumulator, and then wherever [do_rebuild_terms] returns on what it
   answered, the answer is [true] (an obligation on every answer, not
   that the calls return).

   IT ASSUMES [re_create_apply_cont] (of the landed group
   [up_terms]) AND [re_create_switch] (of the landed group
   [switches_up]), what [Rebuilt_expr.create_apply_cont] and
   [Rebuilt_expr.create_switch] answer read as, THROUGH THOSE GROUPS.
   [re_create_switch] speaks only where terms are rebuilt, which
   [rebuilds_terms] gives. With a [Pop] read with its raise kind
   ([trap_reads] of SimplifyExprReadingsSpec.v), each of those claims
   names one term of the model; as no arm of the model has a trap
   action here, no [Pop] of an arm is read in this case.

   At such a simplified expression the text of [rebuild_expr] calls
   the declared [Simplify_switch_expr.rebuild_switch] with the
   continuation that notes the removed operations, marks the term cold where
   the expression is, and calls [after_rebuild]. The declared function runs
   as its text (the claim [text_rebuild_switch]). What the text hands that
   continuation is what the landed [rebuild_switch_kept] says (the proof of
   [simplify_switch_up_correct_gen], whose instance at the choice that picks
   no call is the landed theorem, copies it to say also that the two fields
   that the choice's [the_acc_ok] reads are those of the accumulator given),
   the answers read through the choice's [the_answers_of], which is
   [answers_related_extra] (SimplifyExprCorrectSpec.v); that proof takes
   [answers_related] from it by [answers_related_extra_gives].
   THE PREMISES: the landed groups that [rebuild_switch_kept] takes
   ([cmaps], [apply_conts], [lists], [up_texts], [up_terms],
   [switches], [switches_up], [merges_up], [rewrites], [kepts]),
   [simplified_eliminator] and [inline_terms] (for [re_mark_as_cold]);
   what the run asks is the choice's [asks_up_switch]; and three more:
   - [text_rebuild_switch], A CLAIM ABOUT THE COMPILER, in the form of
     [text_simplify_switch];
   - [switch_parts_held], A LAW OF THE STATES, in the form of the
     invalid case's [invalid_parts_held]: at a state of record, the
     data of a held simplified [Switch] and its count of removed
     operations are held;
   - [rebuild_switch_text_keeps], A WALK OWED: the text with the
     [after_rebuild] that answers what it is given ([answer_pair_up]),
     from a state of record that holds the data and the accumulator,
     where it returns, ends at a state of record that holds what it
     answers, holds what the state of the call held ([grows]) and comes
     after it ([stays]); it is to be proved WHEN THE LIST OF RECORD HAS
     THE CALLS OF THE TEXT THAT TAKE A FUNCTION: [TI.Map.fold] at
     [rebuild_arm]
     (Simplify_switch_expr.v 1265 to 1266), [List.filter_map] at
     [recognize_mergeable_argument] (1276 to 1279), [List.for_all] at
     [enough_arms] (1285), and the local [rebuild_merged_switch] with
     [rebuild_mergeable_argument] and [run] (1328 to 1359; not taken
     where the merge fails, which the asks give).
   THE RESTRICTION: [R], [X], [S], [U], [W], [I] AND [SU] ARE OF NO
   STATE, as [R], [X] and [S] on the way down
   (SimplifySwitchCorrectSpec.v); the case is stated at those readings
   fixed, and at the five others as families of the state.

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
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceSpec.
(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The [after_rebuild] that answers what it is given. *)
Definition answer_pair_up : SimplifyPort.decl.Simplify_common.after_rebuild :=
  fun re uacc => ret (re, uacc).

(* THE CLAIM: the declared [Simplify_switch_expr.rebuild_switch] runs as
   its text, with every [after_rebuild]. *)
(* ASSUMED. Text: Simplify_switch_expr.v 1251 to 1365; the original:
   simplify/simplify_switch_expr.ml 759 to 846 (rebuild_switch).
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

(* THE WALK OWED: the text with [answer_pair_up], from a state of record
   that holds the data and the accumulator, where it returns, ends at a
   state of record that holds what it answers, holds what the state of
   the call held, and comes after it. *)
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
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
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

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
Definition simplify_switch_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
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

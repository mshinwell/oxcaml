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


(* THE WAY DOWN OF A [Switch] AT THE ONE CHOICE OF THE INDUCTION, WITH
   PREMISES ON ITS CALLS IN THE PLACE OF THE GROUPS [simples] AND
   [environments]: THE SECOND LAYER. Statement only; the proof is in
   SimplifySwitchDownCallsCaseProofs.v, over the first layer
   (SimplifySwitchDownCallsSpec.v). This file is thin on purpose: if the
   predicate of a case ([correct_down_case], SimplifyExprCorrectSpec.v)
   or the property [good] that a case fixes changes, this file is made
   again and the first layer stands.

   WHAT IT IS. [simplify_switch_down_calls_statement] has the conclusion
   of the landed [simplify_switch_down_correct_statement]
   (SimplifySwitchCorrectSpec.v): [correct_down_case] at [is_switch],
   with the readings [R], [X] and [S] at every state. Its premises are
   those of the landed statement WITHOUT [simples R] and
   [environments R name_of (subkind_of X)], and WITHOUT the walk owed
   [switch_text_keeps]; in their place, the claims and the keeps that
   [switch_down_states_statement] takes (the head of that file lists
   what is asked less, what more, and what is still of every call), and
   the calls of every [Switch] that the case meets: AT EACH STATE OF
   RECORD WITH [ok] THAT HOLDS AN ACCUMULATOR AND A [Switch], for the
   environment of the model that the accumulator reads as, the calls of
   that [Switch] are as [switch_down_calls] asks. The case is a statement
   of every term and every state, so its premise on calls is of every
   such state; it is of the calls of the text of [simplify_switch] from
   there, and of no other call. IT IS ASKED OF EVERY ACCUMULATOR AND
   [Switch] THAT A STATE OF RECORD HOLDS TOGETHER, with the environment
   that the accumulator reads as, ALSO OF PAIRS THAT NO RUN OF SIMPLIFY
   BRINGS TOGETHER: nothing in the statement says that such a pair
   occurs. The landed case has the same limit in its own premises.

   THE READINGS. As in the landed case: [R], [X] and [S] are of no
   state.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
From SimplifyPort.decl Require Flambda Downwards_acc.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export SimplifySwitchCorrectSpec
  SimplifySwitchDownCallsSpec.

Definition simplify_switch_down_calls_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    library -> SimplifySwitchContractsSpec.switches R X S ->
    normal_mode_claim -> fold_right_text_claim ->
    fold_left_map2_text_claim -> list_rev_claim ->
    readings_follow (record_states starts) (fun _ => R) ->
    good_meet_valued good -> good_kept_by_meets good ->
    text_simplify_switch ->
    ti_filter_map_text_claim S -> switch_keeps (record_states starts) ->
    cue_update_keeps (record_states starts) ->
    switch_bindings_held (record_states starts) S ->
    cue_parts_held (record_states starts) X ->
    (forall (s : ocaml_state) (dacc : SimplifyPort.decl.Downwards_acc.t)
       (sw : SimplifyPort.decl.Flambda.Switch.t)
       (tenv : FlambdaTypingEnv.Typing_env.t),
       ok (record_states starts) s ->
       held (record_states starts) s (dacc, sw) ->
       accumulator_reads R dacc tenv ->
       switch_down_calls (record_states starts) (fun _ => R) X S dacc sw tenv
         s) ->
    correct_down_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_switch.

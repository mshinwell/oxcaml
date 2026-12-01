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


(* THE TWO WAYS OF A [Let_static] IN THE INDUCTION OVER A TERM.

   THE WAY DOWN: the
   premise [down_case .. is_let_static] of the induction
   (SimplifyExprInductionSpec.v) at the one choice
   (SimplifyExprCorrectSpec.v: [correct_down_case .. is_let_static]):
   the way down at every smaller fuel gives the way down of
   [simplify_expr] at the fuel, at the terms that are a [Let_static]
   that the choice covers ([let_static_class],
   SimplifyLetStaticCaseSpec.v). The theorem is
   [simplify_let_static_down_correct]. AND THE WAY UP
   ([simplify_let_static_up_correct], [correct_up_case ..
   is_let_static]), at the end of this file. Statements only; the proofs
   are in SimplifyLetStaticCorrectProofs.v.

   WHAT THE TEXT DOES, AND WHAT GIVES EACH STEP. The text is that of a
   [Let] ([simplify_let], [simplify_let0]): [Expr.descr] answers a
   [Let]; its opening gives the pattern [Static] and the body; the
   lifted constants are set aside; the defining expression is
   [Static_consts] of a group that reads as the group of the term
   ([let_static_reads_arm]); [simplify_named] answers a result (what the
   [Let_static] asks, [let_static_asks_arm]: no binding to place, the
   group rebuilt among the lifted constants of the accumulator, claim
   (1); not in a closure; at the toplevel); the constants are put back,
   the data flow is recorded, and the body goes down at a smaller fuel
   under an environment that follows the group (claim (2)); the function
   that it is given makes the simplified [Let] and calls the
   [down_to_up] given. The exits of the body are those of the
   [Let_static] (the model's [let_static_exits_shown]).

   THE PREMISES: the landed groups [let_texts] and [let_results] at the
   readings of every state, and the six claims of the calls of a [Let]
   that the list of record does not have, [let_run_claims]
   (SimplifyLetCorrectSpec.v, the way down of a [Let]): the same calls.
   Nothing new is assumed here: what is asked of the run of a
   [Let_static] is in the arms of the choice.

   THE WAY UP ([simplify_let_static_up_correct_statement]), AT READINGS
   OF NO STATE ([R], [X], [G], [U], [I] the same at every state), as the
   way up of a [Let] (SimplifyLetCorrectSpec.v): the text of
   [rebuild_expr] opens the simplified [Let] ([simplified_eliminator]),
   and its local function on the rest is [rebuild_expr] one unit of fuel
   below on the simplified body, with a function that calls
   [rebuild_let]: the way up below gives the body, rebuilt from the same
   state and accumulator under the environment that follows the group
   (what the body asks is in [let_static_asks_up_arm]); the accumulator
   that the body is rebuilt to has the flow result of the one given
   ([up_post]), so the fold of
   [keep_lifted_constant_only_if_used] keeps the group there; the walk of
   [rebuild_let] at a [Let_static] (SimplifyLetStaticCaseSpec.v,
   [let_static_rebuild], proved) gives the [Let_static] of the group
   rebuilt; the model's rules ([let_static_class_rebuilt], proved, from
   [let_static_bindings_rebuilt]) give the rebuilding. THE PREMISES: the
   groups of the walk ([let_rebuild_claims], [inline_texts],
   [inline_terms], and [let_static_up_claims]); the landed
   [simplified_eliminator]; and of the two laws [let_up_claims] of the
   way up of a [Let], the first ([let_parts_held]: the simplified [Let]
   that [se_parts] reads of a held expression is held).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyExprFormsSpec SimplifyExprCorrectSpec
  SimplifyLetDownSpec SimplifyLetRebuildSpec SimplifyLetCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec.
Import ListNotations.

(* THE STATEMENT OF THE WAY DOWN: at the one choice, from the landed
   groups at the readings of every state and the claims of the calls of a
   [Let], the premise of the way down at a [Let_static]. *)
Definition simplify_let_static_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_static.

(* THE STATEMENT OF THE WAY UP: at the one choice, at readings of no
   state, from the claims of the walks of [rebuild_let], the landed
   groups and the law [let_parts_held], the premise of the way up at a
   [Let_static]. *)
Definition simplify_let_static_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (G : SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_up_claims (record_states starts) X U I ->
    SimplifyLetStaticCaseSpec.let_static_up_claims (record_states starts) X
      U G ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S)
      (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu good
      is_let_static.

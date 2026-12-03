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
   the way down at every smaller fuel and the way up at every fuel
   ([down_below]) give the way down of [simplify_expr] at the fuel, at
   the terms that are a [Let_static] that the choice covers (its group
   of [let_static_class], SimplifyLetStaticCaseSpec.v); the proof uses
   only the way down below. The theorem is
   [simplify_let_static_down_correct]. AND THE WAY UP
   ([simplify_let_static_up_correct], [correct_up_case ..
   is_let_static]), at the end of this file. Statements only; the proofs
   are in SimplifyLetStaticCorrectProofs.v.

   WHAT THE TEXT DOES, AND WHAT GIVES EACH STEP. The text is that of a
   [Let] ([simplify_let], [simplify_let0]): [Expr.descr] answers a
   [Let]; its opening gives the pattern [Static] and the body; the
   lifted constants are set aside; the defining expression is
   [Static_consts] of a group that reads as the group of the term
   ([let_static_reads_arm]); [simplify_named] answers a result (among
   what the [Let_static] asks, [let_static_asks_arm] with
   [let_static_after_result] and [group_lifted]: no binding to place,
   the group rebuilt among the lifted constants of the accumulator,
   claim (1); not in a closure; at the toplevel; the whole is those
   definitions); the constants are put back, the data flow is recorded,
   and the body goes down at a smaller fuel under an environment that
   follows the group (claim (2)); the function
   that it is given makes the simplified [Let] and calls the
   [down_to_up] given. The exits of the body are those of the
   [Let_static] (the model's [let_static_exits_shown]).

   THE PREMISES: the landed groups [let_texts] and [let_results] at the
   readings of every state, and the six claims of the calls of a [Let]
   that the list of record does not have, [let_run_claims]
   (SimplifyLetCorrectSpec.v, the way down of a [Let]): the same calls.
   Nothing new is assumed here: what is asked of the run of a
   [Let_static] is in the arms of the choice.

   THE WAY UP ([simplify_let_static_up_correct_statement]). The
   statement fixes [R], [X], [S], [G], [U], [W] and [I] (the same at
   every state); [Iu], [Ps], [PRp] and [PRt] are families of the state.
   As the way up of a [Let] (SimplifyLetCorrectSpec.v): the text of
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
   rebuilt; [let_static_class_rebuilt] gives the rebuilding: a lemma of
   this folder, not a rule of the model (stated in
   SimplifyLetStaticCaseSpec.v, proved in SimplifyLetStaticCaseProofs.v),
   derived from the model's [let_static_bindings_rebuilt]. THE
   PREMISES: the groups of the walk ([let_rebuild_claims],
   [inline_texts], [inline_terms], and [let_static_up_claims]); the
   landed [simplified_eliminator]; and, of the two laws of the way up
   of a [Let] (the record [let_up_claims], SimplifyLetCorrectSpec.v),
   the first alone, as its Definition [let_parts_held_law]: at a state
   of record ([ok]), the simplified [Let] that [se_parts] reads of a
   simplified expression held at that state is held at that state
   (ASSUMED there; the whole is the definition). The second,
   [no_phantom_occurrences], is not taken.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyExprFormsSpec SimplifyExprCorrectSpec
  SimplifyLetDownSpec SimplifyLetRebuildSpec SimplifyLetCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
Import ListNotations.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceSpec.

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
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
Definition simplify_let_static_down_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts Rs Xs Ss Gs Us
      Ws Is Iu Ps PRp PRt good
      is_let_static.

(* THE STATEMENT OF THE WAY UP: at the one choice, at [R], [X], [S],
   [G], [U], [W] and [I] fixed (the other readings families of the
   state), from the claims of the walks of [rebuild_let], the landed
   groups and the law [let_parts_held_law] alone, the premise of the way
   up at a [Let_static]. *)
Definition simplify_let_static_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (G : SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_parts_held_law (record_states starts) X ->
    SimplifyLetStaticCaseSpec.let_static_up_claims (record_states starts) X
      U G ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S)
      (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good
      is_let_static.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
Definition simplify_let_static_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (G : SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_parts_held_law (record_states starts) X ->
    SimplifyLetStaticCaseSpec.let_static_up_claims (record_states starts) X
      U G ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S)
      (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good
      is_let_static.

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


(* This file states the two premises of the induction over a term at a
   [Let_static], at the choice of SimplifyExprCorrectSpec.v:
   [correct_down_case] and [correct_up_case] at [is_let_static], and their
   forms at every choice of the clauses at a direct call (the statements
   ending in _gen_statement). The proofs are in
   SimplifyLetStaticCorrectProofs.v. README.md explains the terms reading,
   the choice, the induction over a term, the way down and up, and states
   of record. This file follows no file of the compiler.

   The choice covers a [Let_static] whose group is of [let_static_class],
   and asks of it [let_static_asks_arm] on the way down and
   [let_static_asks_up_arm] on the way up (SimplifyLetStaticCaseSpec.v).

   [simplify_let_static_down_correct_statement] concludes the way down of
   [simplify_expr] at a [Let_static] from the way down at every smaller fuel
   and the way up at every fuel ([down_below]). It assumes [let_texts] and
   [let_results] at the readings of every state, and [let_run_claims]
   (SimplifyLetCorrectSpec.v) at the states of record.

   [simplify_let_static_up_correct_statement] concludes the way up of
   [rebuild_expr] at a [Let_static] from the way up at every smaller fuel
   ([up_below]), for readings [R], [X], [S], [G], [U], [W] and [I] that are
   the same at every state. It assumes [let_rebuild_claims], [inline_texts],
   [inline_terms], [simplified_eliminator], [let_static_up_claims] and
   [let_parts_held_law], the first of the two laws of [let_up_claims]. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyExprFormsSpec SimplifyExprCorrectSpec
  SimplifyLetDownSpec SimplifyLetRebuildSpec SimplifyLetCorrectSpec.
From SimplifyAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
Import ListNotations.
From SimplifyAgainstModel Require SimplifyExprGeneralChoiceSpec.

(* The premise of the induction for the way down at a [Let_static], at the
   choice. *)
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
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static.

(* The statement above at every choice of the clauses at a direct call
   (SimplifyExprGeneralChoiceSpec.v), with the same premises. Its instance
   at [D_none], which picks no call, is the statement above. *)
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
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts Rs Xs Ss Gs Us
      Ws Is Iu Ps PRp PRt good
      is_let_static.

(* The premise of the induction for the way up at a [Let_static], at the
   choice, where seven of the readings are the same at every state. *)
Definition simplify_let_static_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (G : SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_parts_held_law (record_states starts) X ->
    SimplifyLetStaticCaseSpec.let_static_up_claims (record_states starts) X
      U G ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S)
      (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good
      is_let_static.

(* The statement above at every choice of the clauses at a direct call
   (SimplifyExprGeneralChoiceSpec.v), with the same premises. Its instance
   at [D_none], which picks no call, is the statement above. *)
Definition simplify_let_static_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (G : SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_parts_held_law (record_states starts) X ->
    SimplifyLetStaticCaseSpec.let_static_up_claims (record_states starts) X
      U G ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S)
      (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good
      is_let_static.

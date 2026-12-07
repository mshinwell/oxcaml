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

(* CR mshinwell: the field [text_eb_rebuild_invalid] (lines 116 to 130 at
   9e0849ea41, with its comment) writes out the body of [rebuild_invalid],
   the call of [RE.create_invalid] and then of the continuation, and not
   only the application of a declared function, of Expr_builder.v, lines
   747 to 750 (expr_builder.ml, lines 537 to 538). That text is
   Expr_builder.v of the Rocq text, which follows
   middle_end/flambda2/simplify/expr_builder.ml (Git blob
   a3609b8b785da3faf9aa88fdb5f28d697ec5f50a), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)


(* The case [Invalid] of the induction over a term, at the choice of
   SimplifyExprCorrectSpec.v: [correct_down_case] and [correct_up_case] at
   [is_invalid]. The proofs are in SimplifyInvalidCorrectProofs.v. README.md
   explains the terms reading, contract, Rocq text of Simplify, induction over a
   term, choice, way down, way up and states of record.

   On the way down, [simplify_expr] (Simplify_expr.v, lines 261 to 284) passes
   the accumulator and the result of the declared
   [Simplified_expr.simplified_invalid] to [down_to_up]. On the way up,
   [rebuild_expr] (lines 66 to 106) opens a simplified expression that is the
   terminator Invalid alone and calls the declared
   [Expr_builder.rebuild_invalid] with a continuation that calls
   [UA.notify_removed] on the count of removed operations, [RE.mark_as_cold] if
   the expression is cold, and [after_rebuild].

   Given [down_below] or [up_below], [simplify_invalid_down_correct_statement]
   and [simplify_invalid_up_correct_statement] conclude: if the function returns
   from a state with [ok] at which [down_pre] or [up_pre] holds, its
   continuation, run at the same fuel of the run from some state with [ok] that
   comes after the first and on some values at which [down_post] or [up_post]
   holds, returns the same value and state.

   The fields of [invalid_up_texts] are unproved claims, and so are the laws
   [uses_follow], [invalid_parts_held] and [up_reads_follow]. This file
   follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Continuation Downwards_acc Expr_builder
  Flambda Rebuilt_expr Removed_operations Simplified_expr Upwards_acc.
Require Simplify.env.Upwards_acc.
From SimplifyAgainstModel Require SimplifyLetDownSpec
  SimplifyExprInlineContractsSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyAgainstModel Require SimplifyExprGeneralChoiceSpec.

(* If a state [s] with [ok] holds an accumulator and a continuation, every list
   of uses that [the_uses_of] gives the continuation in that accumulator at [s]
   is also given at every state after [s]. It is not derived here from
   [expr_state_laws] or [readings_follow]. *)
Definition uses_follow (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s s' : ocaml_state) (dacc : DA.t)
    (k : Simplify.decl.Continuation.t) (uses : uses_type),
    ok St s -> SimplifyStatesSpec.stays St s s' -> held St s (dacc, k) ->
    the_uses_of Rs Xs s dacc k uses -> the_uses_of Rs Xs s' dacc k uses.

(* The way down of [Invalid] at the choice. It assumes [let_results] at the
   readings of every state, and [uses_follow] at the states of record. *)
Definition simplify_invalid_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, SimplifyLetDownSpec.let_results (Xs s)) ->
    uses_follow (record_states starts) Rs Xs ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good is_invalid.

(* The statement above at every choice of the clauses at a direct call
   (SimplifyExprGeneralChoiceSpec.v), with the same premises; at [D_none],
   which picks no call, it is the statement above. *)
Definition simplify_invalid_down_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, SimplifyLetDownSpec.let_results (Xs s)) ->
    uses_follow (record_states starts) Rs Xs ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts Rs Xs Ss Gs Us
      Ws Is Iu Ps PRp PRt good is_invalid.

(* Claims about the declared calls of the way up of [Invalid], under the
   reading [X]. *)
Record invalid_up_texts (X : expr_readings) : Prop := {
  (* [Expr_builder.rebuild_invalid] runs as its text, lines 747 to 750 of
     Expr_builder.v (rebuild_invalid of simplify/expr_builder.ml):
     [RE.create_invalid] of the reason, then the continuation. *)
  text_eb_rebuild_invalid :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (reason : Simplify.decl.Flambda.Invalid.t)
      (k : Simplify.decl.Rebuilt_expr.t ->
           Simplify.decl.Upwards_acc.t ->
           M (Simplify.decl.Rebuilt_expr.t
              * Simplify.decl.Upwards_acc.t))
      (n : nat) (s : ocaml_state),
      run (Simplify.decl.Expr_builder.rebuild_invalid uacc reason k) n s
      = run (bind (Simplify.decl.Rebuilt_expr.create_invalid reason)
               (fun re => k re uacc)) n s;
  (* What [RE.create_invalid] returns has the model's [Invalid] as a reading.
     The compiler's function is create_invalid of simplify/rebuilt_expr.ml. *)
  re_create_invalid :
    forall reason : Simplify.decl.Flambda.Invalid.t,
      if_returns (Simplify.decl.Rebuilt_expr.create_invalid reason)
        (fun re => rebuilt_reads X re FlambdaTermLanguage.Invalid);
  (* [UA.notify_removed] runs as its text. This is the field
     [text_ua_notify_removed] of [switches_up]
     (SimplifySwitchUpContractsSpec.v), word for word. *)
  text_ua_notify_removed :
    forall (op : Simplify.decl.Removed_operations.t)
      (uacc : Simplify.decl.Upwards_acc.t),
      runs_as_text (Simplify.decl.Upwards_acc.notify_removed op uacc)
        (ua_text X)
        (Simplify.env.Upwards_acc.notify_removed op (ua_text X uacc))
}.

(* At a state with [ok] that holds a simplified expression whose terminator, by
   [se_parts], is Invalid, the state holds its reason and its count of removed
   operations. *)
Definition invalid_parts_held (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s : ocaml_state) (se : Simplify.decl.Simplified_expr.t)
    (lets : Simplify.decl.Simplified_expr.simplified_lets_and_let_conts_)
    (reason : Simplify.decl.Flambda.Invalid.t)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    ok St s -> held St s se ->
    se_parts (Xs s) se
    = (lets, Simplify.decl.Simplified_expr.Simplified_invalid reason,
       removed, is_cold) ->
    held St s reason /\ held St s removed.

(* If a state [s] with [ok] holds an upwards accumulator, then at every state
   after [s] it has the same [ue_of], creation accumulator and result of the
   flow, its names by [uacc_names] at [s] are still its names, and [the_acc_ok]
   still holds if it held at [s]. *)
Definition up_reads_follow (St : states)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    : Prop :=
  forall (s s' : ocaml_state) (uacc : Simplify.decl.Upwards_acc.t),
    ok St s -> SimplifyStatesSpec.stays St s s' -> held St s uacc ->
    ue_of (Xs s') uacc = ue_of (Xs s) uacc
    /\ Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs s') uacc)
       = Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
    /\ Simplify.env.Upwards_acc.flow_result (ua_text (Xs s') uacc)
       = Simplify.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
    /\ (forall names : list FlambdaIdentifiers.variable,
          uacc_names (Xs s) (Us s) uacc names ->
          uacc_names (Xs s') (Us s') uacc names)
    /\ (the_acc_ok Xs s uacc -> the_acc_ok Xs s' uacc).

(* The way up of [Invalid] at the choice. It assumes [simplified_eliminator],
   [inline_terms] and [invalid_up_texts] at the readings of every state, and
   [invalid_parts_held] and [up_reads_follow] at the states of record. *)
Definition simplify_invalid_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    (forall s : ocaml_state,
       SimplifyExprInlineContractsSpec.inline_terms (Rs s) (Xs s) (Us s)
         (Is s)) ->
    (forall s : ocaml_state, invalid_up_texts (Xs s)) ->
    invalid_parts_held (record_states starts) Xs ->
    up_reads_follow (record_states starts) Xs Us ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good is_invalid.

(* The statement above at every choice of the clauses at a direct call
   (SimplifyExprGeneralChoiceSpec.v), with the same premises; at [D_none],
   which picks no call, it is the statement above. *)
Definition simplify_invalid_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    (forall s : ocaml_state,
       SimplifyExprInlineContractsSpec.inline_terms (Rs s) (Xs s) (Us s)
         (Is s)) ->
    (forall s : ocaml_state, invalid_up_texts (Xs s)) ->
    invalid_parts_held (record_states starts) Xs ->
    up_reads_follow (record_states starts) Xs Us ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts Rs Xs Ss Gs Us Ws
      Is Iu Ps PRp PRt good is_invalid.

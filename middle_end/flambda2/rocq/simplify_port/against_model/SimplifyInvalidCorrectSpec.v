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


(* THE CASE [Invalid] OF THE INDUCTION OVER A TERM, AT THE ONE CHOICE
   (SimplifyExprCorrectSpec.v): the premises [correct_down_case] and
   [correct_up_case] at [is_invalid], from the groups of claims below.
   Statements only; the proofs are in SimplifyInvalidCorrectProofs.v.

   THE WAY DOWN ([simplify_invalid_down_correct_statement]). At a term read as
   [Invalid], the text of [simplify_expr] (Simplify_expr.v 175 to 191)
   asks [Expr.descr], which answers [Invalid message] (the reading of
   the choice), then the declared [Simplified_expr.simplified_invalid]
   of [Invalid.Message message], and calls [down_to_up] on the
   accumulator given and its answer. So, where the run of
   [simplify_expr] RETURNS [out] at [s'], [out] and [s'] are what a run
   of the [down_to_up] given returns, at the same fuel of the run, from a state
   with [ok] that the state at which [simplify_expr] is called stays to (that
   state or one after it), on values at which [down_post] holds. The proof of
   [simplify_invalid_down_correct_gen], whose instance at the choice that picks
   no call is the landed theorem, finds them as the text has them: the
   accumulator given, held there; no new use of any continuation (the model's
   [Invalid] has no exit); and a simplified expression that is the terminator
   Invalid alone (the landed claim [se_simplified_invalid] of [let_results],
   SimplifyLetDownSpec.v, at the readings of the state). The statement does not
   say that [simplify_expr] called the [down_to_up], nor how often.
   THE PREMISES: the landed [let_results] at the readings of every
   state; and that the reading of the uses of a continuation of a held
   accumulator, that of the choice, follows the states from a state
   with [ok] ([uses_follow]),
   A LAW OF THE
   READINGS AT A STATE, ASSUMED, not a claim of a call: owed by the
   landed laws that the readings follow the states
   (SimplifyExprStateLawsSpec.v, [expr_state_laws], and the readings of
   types and simples, [readings_follow]), from which it is not derived
   here.

   THE WAY UP ([simplify_invalid_up_correct_statement]). Of a simplified
   expression that is the terminator Invalid alone, the text of
   [rebuild_expr] (Simplify_expr.v 64 to 105) opens it
   ([Simplified_expr.match_t]), goes to its terminator, and asks the
   declared [Expr_builder.rebuild_invalid] with a continuation that asks
   [UA.notify_removed] of the count of removed operations, then
   [RE.mark_as_cold] where the expression is cold, then [after_rebuild].
   So, where the run of [rebuild_expr] RETURNS [out] at [s'], [out] and [s']
   are what a run of the [after_rebuild] given returns, at the same fuel of
   the run, from a state with [ok] that the state at which [rebuild_expr] is
   called stays to (that state or one after it), on values at which
   [up_post] holds. The proof of [simplify_invalid_up_correct_gen], whose
   instance at the choice that picks no call is the landed theorem, finds
   them as the text has them: a term that reads as the model's [Invalid] (a
   rebuilding of [Invalid] under every answers: the model's [wrong_rebuilt],
   [invalid_wrong]) and an accumulator whose upwards environment, creation
   accumulator and free names are those of the one given (the text of
   [notify_removed] changes only the cost metrics). The statement does not
   say that [rebuild_expr] called the [after_rebuild], nor how often.
   THE PREMISES: the landed [simplified_eliminator] and [inline_terms]
   (for [re_mark_as_cold]) at the readings of every state; THE GROUP
   [invalid_up_texts], NEW, at the readings of every state:
   [rebuild_invalid] runs as its text, what [RE.create_invalid] answers
   reads as [Invalid], and (the landed field [text_ua_notify_removed] of
   [switches_up], SimplifySwitchUpContractsSpec.v, word for word)
   [notify_removed] runs as its text; and TWO LAWS OF THE STATES, NEW,
   ASSUMED: [invalid_parts_held] (at a state with [ok], the parts that
   [se_parts] reads of a held terminator Invalid are held: the reason
   and the count of removed operations), [up_reads_follow] (from a state
   with [ok] that holds an upwards accumulator, at every later state:
   its environment, its creation accumulator and the result of its flow
   are the same; its free names and the choice's [the_acc_ok] of it are
   carried forward, where they hold at the first state).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Continuation Downwards_acc Expr_builder
  Flambda Rebuilt_expr Removed_operations Simplified_expr Upwards_acc.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPortAgainstModel Require SimplifyLetDownSpec
  SimplifyExprInlineContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceSpec.

(* THE READING OF THE USES OF THE CHOICE FOLLOWS THE STATES: of an
   accumulator and a continuation held at [s], a state with [ok], the
   uses read at [s] are read at every later state. *)
Definition uses_follow (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s s' : ocaml_state) (dacc : DA.t)
    (k : SimplifyPort.decl.Continuation.t) (uses : uses_type),
    ok St s -> SimplifyStatesSpec.stays St s s' -> held St s (dacc, k) ->
    the_uses_of Rs Xs s dacc k uses -> the_uses_of Rs Xs s' dacc k uses.

(* THE WAY DOWN OF [Invalid], at the one choice, from [let_results] at
   the readings of every state and [uses_follow] (from a state with
   [ok], of an accumulator and a continuation held there, the uses read
   there are read at every later state). *)
Definition simplify_invalid_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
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
    (forall s : ocaml_state, SimplifyLetDownSpec.let_results (Xs s)) ->
    uses_follow (record_states starts) Rs Xs ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good is_invalid.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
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
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, SimplifyLetDownSpec.let_results (Xs s)) ->
    uses_follow (record_states starts) Rs Xs ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts Rs Xs Ss Gs Us
      Ws Is Iu Ps PRp PRt good is_invalid.

(* THE CLAIMS OF THE WAY UP OF [Invalid], under the reading [X]. *)
Record invalid_up_texts (X : expr_readings) : Prop := {
  (* [Expr_builder.rebuild_invalid] runs as its text: [RE.create_invalid]
     of the reason, then the continuation on the term and the
     accumulator given. *)
  (* ASSUMED. Text: Expr_builder.v 747 to 750; the original:
     simplify/expr_builder.ml (rebuild_invalid). MAY FAIL IF the
     declared function does more than its text. Not tested. *)
  text_eb_rebuild_invalid :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (reason : SimplifyPort.decl.Flambda.Invalid.t)
      (k : SimplifyPort.decl.Rebuilt_expr.t ->
           SimplifyPort.decl.Upwards_acc.t ->
           M (SimplifyPort.decl.Rebuilt_expr.t
              * SimplifyPort.decl.Upwards_acc.t))
      (n : nat) (s : ocaml_state),
      run (SimplifyPort.decl.Expr_builder.rebuild_invalid uacc reason k) n s
      = run (bind (SimplifyPort.decl.Rebuilt_expr.create_invalid reason)
               (fun re => k re uacc)) n s;
  (* What [RE.create_invalid] answers reads as the model's [Invalid]. *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (create_invalid). MAY FAIL
     IF the reading of a rebuilt term does not read an invalid term as
     [Invalid]. Not tested. *)
  re_create_invalid :
    forall reason : SimplifyPort.decl.Flambda.Invalid.t,
      if_returns (SimplifyPort.decl.Rebuilt_expr.create_invalid reason)
        (fun re => rebuilt_reads X re FlambdaModel.Invalid);
  (* The landed field [text_ua_notify_removed] of [switches_up]
     (SimplifySwitchUpContractsSpec.v), word for word. *)
  text_ua_notify_removed :
    forall (op : SimplifyPort.decl.Removed_operations.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.notify_removed op uacc)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.notify_removed op (ua_text X uacc))
}.

(* THE PARTS THAT [se_parts] READS OF A HELD TERMINATOR INVALID ARE
   HELD, AT A STATE WITH [ok]: its reason and its count of removed
   operations. A LAW OF THE STATES, ASSUMED. *)
Definition invalid_parts_held (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s : ocaml_state) (se : SimplifyPort.decl.Simplified_expr.t)
    (lets : SimplifyPort.decl.Simplified_expr.simplified_lets_and_let_conts_)
    (reason : SimplifyPort.decl.Flambda.Invalid.t)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    ok St s -> held St s se ->
    se_parts (Xs s) se
    = (lets, SimplifyPort.decl.Simplified_expr.Simplified_invalid reason,
       removed, is_cold) ->
    held St s reason /\ held St s removed.

(* THE READINGS OF A HELD UPWARDS ACCUMULATOR FOLLOW THE STATES, from a
   state with [ok] to every later state: its environment, its creation
   accumulator and the result of its flow are the same; its free names
   and what the choice's [the_acc_ok] reads of it are carried forward.
   A LAW OF THE READINGS AT A STATE, ASSUMED. *)
Definition up_reads_follow (St : states)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    : Prop :=
  forall (s s' : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t),
    ok St s -> SimplifyStatesSpec.stays St s s' -> held St s uacc ->
    ue_of (Xs s') uacc = ue_of (Xs s) uacc
    /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s') uacc)
       = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
    /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s') uacc)
       = SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
    /\ (forall names : list FlambdaModel.variable,
          uacc_names (Xs s) (Us s) uacc names ->
          uacc_names (Xs s') (Us s') uacc names)
    /\ (the_acc_ok Xs s uacc -> the_acc_ok Xs s' uacc).

(* THE WAY UP OF [Invalid], at the one choice, from
   [simplified_eliminator], [inline_terms] and [invalid_up_texts] at the
   readings of every state, and the two laws of the states
   [invalid_parts_held] (at a state with [ok], the parts that
   [se_parts] reads of a held terminator Invalid are held) and
   [up_reads_follow] (from a state with [ok] that holds an upwards
   accumulator, at every later state: its environment, its creation
   accumulator and the result of its flow are the same; its free names
   and the choice's [the_acc_ok] of it are carried forward). *)
Definition simplify_invalid_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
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
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    (forall s : ocaml_state,
       SimplifyExprInlineContractsSpec.inline_terms (Rs s) (Xs s) (Us s)
         (Is s)) ->
    (forall s : ocaml_state, invalid_up_texts (Xs s)) ->
    invalid_parts_held (record_states starts) Xs ->
    up_reads_follow (record_states starts) Xs Us ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good is_invalid.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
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
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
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

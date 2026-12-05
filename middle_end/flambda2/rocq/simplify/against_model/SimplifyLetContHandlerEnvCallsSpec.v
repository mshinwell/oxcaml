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

(* Two calls that the way down of a [Let_cont] makes on the environment of
   a handler after the join, and what they do to the readings of its typing
   environment. The proofs are in SimplifyLetContHandlerEnvCallsProofs.v.
   README.md explains the terms reading, contract, claim of text, states of
   record, [ok] and held, and which join and which meet are meant.

   After [Join_points.compute_handler_env], the way down passes the handler
   environment to [DE.with_code_age_relation] and its result to
   [DE.bump_current_level_scope] (Simplify_let_cont_expr.v 1955 to 1959;
   simplify/simplify_let_cont_expr.ml 1369 to 1370). The first replaces the code
   age relation of the typing environment; the second gives its current level
   the next scope, and the level keeps its contents (types/env/typing_env.ml
   919, and 921 to 922 with 103).

   The file declares two unproved claims of text ([handler_denv_texts]) and
   defines two claims on the typing environment, each at one call: one fuel, one
   state and one environment ([code_age_reads_at], [bump_scope_reads_at]). Each
   statement starts from a state of record with [ok] that holds the inputs. If
   the outer call returns and the claim holds at the inner call, every model
   environment that is a reading of the input typing environment before the call
   is a reading of the output typing environment afterwards: the call keeps the
   readings. They assume [handler_denv_texts] and [expr_state_laws]
   (SimplifyExprStateLawsSpec.v). The file follows no file of the compiler and
   writes out neither function. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Downwards_env Flambda2_types.
From SimplifyAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Module DEd := Simplify.decl.Downwards_env.
Module DEt := Simplify.env.Downwards_env.
Module TEd := Simplify.decl.Flambda2_types.Typing_env.

Local Abbreviation CARt :=
  Simplify.decl.Flambda2_types.Code_age_relation.t.

(* ======================================================================== *)
(* 1. The two claims of text                                                *)
(* ======================================================================== *)

Record handler_denv_texts (Xs : ocaml_state -> expr_readings) : Prop := {
  (* [DE.with_code_age_relation] runs as its text, through [de_text] at any
     state [sx]. Text: env/Downwards_env.v 1891 to 1896; the original:
     simplify/env/downwards_env.ml 764 to 767. *)
  text_de_with_code_age_relation :
    forall (sx : ocaml_state) (car : CARt) (denv : DEd.t),
      runs_as_text (DEd.with_code_age_relation car denv) (de_text (Xs sx))
        (DEt.with_code_age_relation car (de_text (Xs sx) denv));
  (* [DE.bump_current_level_scope] runs as its text, through [de_text] at
     any state [sx]. Text: env/Downwards_env.v 754 to 757; the original:
     simplify/env/downwards_env.ml 329 to 330. *)
  text_de_bump_current_level_scope :
    forall (sx : ocaml_state) (denv : DEd.t),
      runs_as_text (DEd.bump_current_level_scope denv) (de_text (Xs sx))
        (DEt.bump_current_level_scope (de_text (Xs sx) denv))
}.

(* ======================================================================== *)
(* 2. The two claims on the typing environment, each at one call            *)
(* ======================================================================== *)

(* The claim that one call of [T.Typing_env.with_code_age_relation], at the
   fuel [n] and the state [s], keeps the readings of [te]. Read:
   types/env/typing_env.ml 919, which replaces the relation in the record. *)
Definition code_age_reads_at (Rs : ocaml_state -> readings) (te : TEd.t)
    (car : CARt) (n : nat) (s : ocaml_state) : Prop :=
  forall (te' : TEd.t) (s' : ocaml_state),
    run (TEd.with_code_age_relation te car) n s = Returned te' s' ->
    forall tenv : Typing_env.t,
      env_reads (Rs s) te tenv -> env_reads (Rs s') te' tenv.

(* The same claim of one call of [T.Typing_env.bump_current_level_scope].
   Read: types/env/typing_env.ml 921 to 922 with 103: the current level
   gets the next scope and keeps its contents. *)
Definition bump_scope_reads_at (Rs : ocaml_state -> readings) (te : TEd.t)
    (n : nat) (s : ocaml_state) : Prop :=
  forall (te' : TEd.t) (s' : ocaml_state),
    run (TEd.bump_current_level_scope te) n s = Returned te' s' ->
    forall tenv : Typing_env.t,
      env_reads (Rs s) te tenv -> env_reads (Rs s') te' tenv.

(* ======================================================================== *)
(* 3. The two statements                                                    *)
(* ======================================================================== *)

(* [DE.with_code_age_relation] from a state of record with [ok] that holds
   its inputs: where it returns and [code_age_reads_at] holds at the inner
   call, it keeps the readings of the typing environment ([port_de_te]). *)
Definition de_with_code_age_reads_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings),
    let St := record_states starts in
    expr_state_laws St Xs Us Ws ->
    handler_denv_texts Xs ->
    forall (car : CARt) (denv denv' : DEd.t) (n : nat) (s s' : ocaml_state),
      ok St s ->
      held St s (car, denv) ->
      run (DEd.with_code_age_relation car denv) n s = Returned denv' s' ->
      (* CR-someday mshinwell: [code_age_reads_at] may fail for a reading that
         carries the code age relation of the typing environment, which the
         model's environment has and its meet of code identifiers uses
         ([meet_code_id], FlambdaMeet.v). *)
      code_age_reads_at Rs (port_de_te Xs s denv) car n s ->
      forall tenv : Typing_env.t,
        env_reads (Rs s) (port_de_te Xs s denv) tenv ->
        env_reads (Rs s') (port_de_te Xs s' denv') tenv.

(* [DE.bump_current_level_scope] at the states of record: the same, with
   [bump_scope_reads_at]. *)
Definition de_bump_scope_reads_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings),
    let St := record_states starts in
    expr_state_laws St Xs Us Ws ->
    handler_denv_texts Xs ->
    forall (denv denv' : DEd.t) (n : nat) (s s' : ocaml_state),
      ok St s ->
      held St s denv ->
      run (DEd.bump_current_level_scope denv) n s = Returned denv' s' ->
      (* CR-someday mshinwell: [bump_scope_reads_at] may fail for a reading that
         carries the scopes of the levels of the typing environment, which the
         model's environment has ([Typing_env.current_level],
         FlambdaTypingEnv.v). *)
      bump_scope_reads_at Rs (port_de_te Xs s denv) n s ->
      forall tenv : Typing_env.t,
        env_reads (Rs s) (port_de_te Xs s denv) tenv ->
        env_reads (Rs s') (port_de_te Xs s' denv') tenv.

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

(* CR mshinwell: [one_use_asks_symbols_calls] asks three calls of
   [compute_handler_env] in the order of the compiler's text
   ([compute_use_env_with_ids], DE.with_typing_env,
   DE.add_lifted_constant_state; middle_end/flambda2/simplify/
   join_points.ml, lines 329 to 361), as [one_use_asks_calls] of
   SimplifyJoinHandlerOneUseStatesSpec.v does. It is a predicate of
   these proofs, not a transcription of that text as a function
   (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)

(* THE ENVIRONMENT OF A HANDLER FOR ONE INLINABLE USE, MADE OF THAT USE
   AND OF THE CONSTANTS LIFTED AFTER THE FORK ([compute_handler_env],
   Join_points.v 463 to 614, in the case of the lines 547 to 611), AT
   THE STATES OF RECORD: the form of the states of
   [handler_env_made_of_one_use_with_symbols_statement]
   (SimplifyJoinHandlerOneUseMadeWithSpec.v), after
   [handler_one_use_made_statement]
   (SimplifyJoinHandlerOneUseMadeStatesSpec.v). The proof is in
   SimplifyJoinHandlerOneUseMadeWithStatesProofs.v.

   THE CONCLUSION is that of SimplifyJoinHandlerOneUseMadeStatesSpec.v
   with [use_made_with ... [] symbols] in the place of [use_made]: the
   typing environment of the text of the environment for the handler
   reads, AT THE STATE AFTER, as an environment of the model that
   knows the names of the use, the parameters and the symbols of the
   constants lifted after the fork, and is shown of the use.

   THE PREMISE ON THE COMPILER'S SIDE
   ([port_handler_one_use_symbols_premise]) is the whole premise of
   that statement, PART BY PART as
   [port_handler_one_use_premise_parts_statement]
   (SimplifyJoinHandlerOneUseStatesSpec.v) gives it, with ONE PART
   CHANGED: the nest of the addition of the lifted constants.
   [one_use_asks_calls] asks that the addition lose no reading;
   [one_use_asks_symbols_calls] asks that, for each environment of
   the model that the one before the addition read as, the one after
   reads as that one with the symbols added ([symbols_added]). It is
   the landed nest, at the states, of [one_use_asks_symbols]
   (SimplifyJoinHandlerOneUseMadeWithSpec.v). The other six parts are
   the landed ones, by their names and in their order.

   THE HYPOTHESES OF THE MODEL ALONE, which are no part of that
   premise and of no machine: the property [good] of the conclusion
   gives [use_good], as there; and [symbols_hold] of every valuation
   under the static environment of a run that is [good], as in
   SimplifyJoinHandlerOneUseMadeWithSpec.v.

   NO NEW STATEMENT OVER A MACHINE. The premise is written in the form
   of the states only: the six landed parts are those that the landed
   instance is, part by part; the new nest is written in the form of
   the states, beside [one_use_asks_calls], and has no form over a
   machine here. (Where one is wanted, it is the landed
   [gone_use_asks_calls] of SimplifyJoinHandlerOneUseMachineSpec.v
   with the same last line changed, and the proof that the instance is
   this nest is that of [port_one_use_conditions_iff], third part.)

   NOT SAID: that the function returns; anything of an exception;
   anything of the other fields of the environment answered; anything
   of [cut_after], which this case does not read. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_debug_uid Flambda_kind Inlining_history
  Inlining_state Int_ids Lifted_constant_state List Name Name_mode
  One_continuation_use Or_bottom Replay_history Scope Simple Target_system
  Variable_.
From SimplifyPortAgainstModel Require Import SimplifyJoinHandlerOneUseSpec
  SimplifyJoinHandlerOneUseMadeWithSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyJoinHandlerOneUseStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The nest of the addition of the lifted constants                      *)
(* ======================================================================== *)

(* THE ADDITION OF THE LIFTED CONSTANTS ADDS THE SYMBOLS: A CONDITION ON
   THE CALLER, RELAYED AS A NEST, NO CLAIM. IT IS NO RECORD OF ONE RUN.
   [one_use_asks_calls] (SimplifyJoinHandlerOneUseStatesSpec.v), word
   for word but for its last line: where [DE.add_lifted_constant_state]
   returns, for every environment of the model that the typing
   environment of the text before the addition read as, at the state
   of the addition, the one of what it answers reads, at the state
   after, as an environment that is that one with the symbols added.
   It does not say that a call returns. *)
Definition one_use_asks_symbols_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (lifted : LCS.t)
    (symbols : list (symbol * flambda_type)) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (replay, params', use, lifted)
    (SimplifyPort.Join_points.compute_use_env_with_ids replay false params'
       use)
    (fun _ answer s1 =>
       forall te : TEd.t,
         later_ok St s1 (use3_env answer, te, lifted)
           (DEd.with_typing_env (use3_env answer) te)
           (fun s denv2 s2 =>
              te = port_de_te Xs s (use3_env answer) ->
              later_ok St s2 (denv2, lifted)
                (DEd.add_lifted_constant_state (Some tt) denv2 lifted)
                (fun s3 denv3 s' =>
                   forall tenv : Typing_env.t,
                     env_reads (Rs s3) (port_de_te Xs s3 denv2) tenv ->
                     exists tenv' : Typing_env.t,
                       env_reads (Rs s') (port_de_te Xs s' denv3) tenv'
                       /\ symbols_added tenv tenv' symbols))).

(* ======================================================================== *)
(* 2. The whole premise                                                     *)
(* ======================================================================== *)

(* THE WHOLE PREMISE ON THE COMPILER'S SIDE, PART BY PART: the right side
   of [port_handler_one_use_premise_parts_statement]
   (SimplifyJoinHandlerOneUseStatesSpec.v) with
   [one_use_asks_symbols_calls] in the place of [one_use_asks_calls]. *)
Definition port_handler_one_use_symbols_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (env_at_fork : DEd.t) (lifted : LCS.t)
    (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (symbols : list (symbol * flambda_type)) (s : ocaml_state) : Prop :=
  port_use_env_whole_premise_with_definition St Rs X Xs J tv vr tnm nmr Vs
    replay params' use tenv_use args params kinds s
  /\ one_use_claims St Xs J
  /\ port_u_env_follows St Xs
  /\ held St s (env_at_fork, lifted, extra)
  /\ use_inlinable_from St use s
  /\ no_extra_params_from St J extra s
  /\ one_use_asks_symbols_calls St Rs Xs replay params' use lifted symbols s.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [handler_one_use_made_statement]
   (SimplifyJoinHandlerOneUseMadeStatesSpec.v) with the premise above,
   the hypothesis [symbols_hold], and [use_made_with ... [] symbols] in
   the place of [use_made]. *)
Definition handler_one_use_made_with_symbols_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall symbols : list (symbol * flambda_type),
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation ->
         forall valuation' : env, symbols_hold symbols statics valuation') ->
      forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
        (cut_after : option SimplifyPort.decl.Scope.t) (use : Ud.t)
        (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
        (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
        (params : list variable)
        (kinds : list (flambda_kind * param_subkind)) (n : nat)
        (s : ocaml_state),
        port_handler_one_use_symbols_premise (record_states starts) Rs X Xs
          J tv vr tnm nmr Vs replay params' use env_at_fork lifted extra
          tenv_use args params kinds symbols s ->
        wp
          (SimplifyPort.Join_points.compute_handler_env replay cut_after
             [use] false env_at_fork lifted params' extra)
          (fun result s' =>
             SimplifyPort.Join_points.is_single_inlinable_use result = true
             /\ SimplifyPort.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads (Rs s')
                    (port_de_te Xs s'
                       (SimplifyPort.Join_points.handler_env result))
                  target
                  /\ use_made_with good tenv_use params [] kinds args
                       symbols target)
          any_exn n s.
